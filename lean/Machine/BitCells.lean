import Machine.BitOuter

noncomputable section
open Finset
namespace FixedPoint.Bits

open Tariff
variable {b : Size} {D : Band b} {K i j t n m l q : ℕ} {A : API}
  {R S : Ports} {P Q : Ports → Type}

def memory (h : fits R n) : Tariff.Store R where
  get {x} _ := x
  valid _ := rfl
  rational p := (h p).rat

theorem saves (a : Batch b R n P) (r : fits R m) (h : b.H ≤ m) :
    let y := a.execute (memory r)
    ∀ i, Short (m*(n+1)^2) (y.value i) := by
  induction a with
  | scalar e =>
    intro y i
    change Short _ (e.execute (memory r)).val
    rw [Meter.same]
    exact (scalar e r h).up (by gcongr;omega)
  | both _ _ u v =>
    intro y i
    cases i with
    | inl j => exact (u j).up (by gcongr;omega)
    | inr j => exact (v j).up (by gcongr;omega)
  | @many I inst n P _ u =>
    intro y i
    haveI : Nonempty I := ⟨i.1⟩
    have := Nat.le_mul_of_pos_left (n+1) (Fintype.card_pos (α:=I))
    exact (u i.1 i.2).up (by gcongr;omega)
  | weaken _ _ u => exact u
  | pad _ h u => exact fun i => (u i).up (by gcongr)

/-- A finite tape segment. K pays for the service's response cache.
Only selected narrow cells may escape when the program lowers rank.
Supply and consumption of references are independent of value equality. -/
structure Segment (D : Band b) (K : ℕ) (R : Ports) (P : Ports → Type) (n j : ℕ) where
  key : Type
  [fin : Fintype key]
  value : key → ℝ
  steps : ℕ
  limit : steps ≤ n
  room : Fintype.card key ≤ K*steps
  stored : ∀ i, Short (D.W 32) (value i)
  emit : ∀ T, R ⊑ₚ T → (∀ i, Short (D.W j) (value i) → value i ∈ₚ T) → P T

attribute [instance] Segment.fin

def Located (R : Ports) (w : ℕ) : Ports := fun x => R x × PLift (Short w x)

theorem placed (R : Ports) (w : ℕ) : fits (Located R w) w := fun p => p.2.down

def Segment.cells (a : Segment D K R P n j) :=
  Located (extend R a.value) (D.W j)

def Segment.keep (a : Segment D K R P n j) (r : fits R (D.W i)) (h : i ≤ j) :
    R ⊑ₚ a.cells := fun x => ⟨.inl x,⟨(r x).up (D.mono h)⟩⟩

def Segment.labels (a : Segment D K R P n j) (r : fits R (D.W i)) (h : i ≤ j) : P a.cells :=
  a.emit _ (a.keep r h) fun k p => ⟨.inr ⟨k,rfl⟩,⟨p⟩⟩

def Segment.merge (a : Segment D K R P n j) (c : Segment D K a.cells Q m t) (g : j ≤ t) :
    Segment D K R Q (n+m) t := by
  refine ⟨a.key ⊕ c.key, Sum.elim a.value c.value, a.steps+c.steps,
    Nat.add_le_add a.limit c.limit,?_,?_,?_⟩
  · rw [Fintype.card_sum,mul_add];exact Nat.add_le_add a.room c.room
  · rintro (k|k)
    · exact a.stored k
    · exact c.stored k
  · intro T old give
    refine c.emit T ?_ (fun k => give (.inr k))
    rintro x ⟨u|⟨k,rfl⟩,v⟩
    · exact old u
    · exact give (.inl k) (v.down.up (D.mono g))

def Segment.forget (a : Segment D K R P n j) (size : Packed D i P) (z : Zip P) :
    Segment D K R P n i := by
  refine ⟨a.key,a.value,a.steps,a.limit,a.room,a.stored,?_⟩
  intro T old give
  have y : P (extend R a.value) := a.emit _ (fun v => .inl v) (fun k _ => .inr ⟨k,rfl⟩)
  refine z _ _ T y (size _ Widen.id).some ?_
  rintro x (v|⟨k,rfl⟩) h
  · exact old v
  · exact give k h.down

def Transport (D : Band b) (K : ℕ) (A : API) :=
  ∀ {i j R P n q l}, A i j R P n q l → fits R (D.W i) → j ≤ 32 → Segment D K R P n j

def Code.execute (a : Code b D A R n q l P i j)
    (api : Meets D A) (s : Transport D K A) (k : 1 ≤ K)
    (r : fits R (D.W i)) (h : j ≤ 32) : Segment D K R P n j := by
  induction a with
  | done p => exact ⟨Empty,Empty.elim,0,le_rfl,by simp,fun e => e.elim,fun _ y _ => p _ y⟩
  | @buildBlock R i u P a cost =>
    let v := a.execute (memory r)
    have t (x) : Short (D.W (i+1)) (v.value x) :=
      (saves a r (D.base _) x).up ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
        (Nat.succ_le_succ (b.grow cost)) 2)).trans (D.table i))
    exact ⟨v.key,v.value,v.ops,v.budget,v.writes.trans (Nat.le_mul_of_pos_left _ k),
      fun x => (t x).up (D.mono h),fun _ y f => v.emit _ y (fun x => f x (t x))⟩
  | external g _ => exact s g r h
  | @inspect R n q m P i j p f _ _ yes no =>
    let v := if test : (memory r).get f = 1
      then yes (by simpa [Tariff.Store.valid,flag] using test) r h
      else no (fun e => test (by simp [Tariff.Store.valid,flag,e])) r h
    exact ⟨v.key,v.value,v.steps+1,Nat.succ_le_succ v.limit,
      v.room.trans (Nat.mul_le_mul_left _ (Nat.le_succ _)),v.stored,v.emit⟩
  | @bind R n q m c d e P Q i j t a f u v =>
    have g := a.output api r
    have jt := ((f (frame (D.W j)) (fun x => ⟨(r x).up (D.mono g.1)⟩)
      (g.2 _ Widen.id).some).output api (bounded _)).1
    let y := u r (jt.trans h)
    exact y.merge (v y.cells (y.keep r g.1) (y.labels r g.1) (placed _ _) h) jt
  | reserve _ _ _ y => exact y r h
  | pad _ f y =>
    let v := y r h
    exact ⟨v.key,v.value,v.steps,v.limit.trans f,v.room,v.stored,v.emit⟩
  | up _ f y =>
    let v := y r (f.trans h)
    exact ⟨v.key,v.value,v.steps,v.limit,v.room,v.stored,fun T x p =>
      v.emit T x (fun i h => p i (h.up (D.mono f)))⟩
  | @restart R n q m P Q i j t old small keep _ _ _ y =>
    let p := keep _ _ (Located R (D.W t)) old (small _ Widen.id).some (fun u v => ⟨u,v⟩)
    let v := y _ p (placed _ _) h
    exact ⟨v.key,v.value,v.steps,v.limit,v.room,v.stored,fun _ x => v.emit _ (fun u => x u.1)⟩
  | reset _ g p z v => exact (v r g).forget p z

end FixedPoint.Bits
