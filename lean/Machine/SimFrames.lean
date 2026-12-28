import Machine.OnlineProgress

/-! Proof rules for the actual Online.Simulation invariant. A suffix
contains the still-pending source frames including suspended game calls.
No extra stop test or alternative instruction semantics is used. -/
namespace FixedPoint.Online.Proof

structure Env (S : Type) where
  K : ℕ
  W : ℕ
  x : Input
  o : Service S

structure Point (S : Type) where
  mem : Mem
  past : List Check.Exchange
  backend : S

variable {S : Type} (p : Env S)

def Point.cursor (a : Point S) (t : List Frame) : Cursor := ⟨⟨t,a.mem⟩,a.past⟩
def Point.write (a : Point S) (key : Key) (q : ℚ) : Point S := { a with mem := push a.mem key q }
def Point.set (a : Point S) (s : String) (q : ℚ) := a.write ⟨s,0,0,0⟩ q
def Point.atCall (a : Point S) (q : Request) : Point S :=
  let b := p.o a.backend q
  ⟨⟨a.mem.heap,b.1⟩,(q,b.1)::a.past,b.2⟩

/-- The invariant is closed backwards from actual finish instructions.
Each rule justifies a single dispatch in the original controller. -/
inductive Safe : List Frame → Point S → Prop
  | internal {f t} {a b : Point S}
      (go : step p.K p.W (a.cursor f).current = .next (b.cursor t).current)
      (past : b.past = a.past) (state : b.backend = a.backend)
      (tail : Safe t b) : Safe f a
  | external {f t} {a : Point S} {q}
      (go : step p.K p.W (a.cursor f).current = .ask q ⟨t,⟨a.mem.heap,[]⟩⟩)
      (len : (p.o a.backend q).1.length ≤ p.K)
      (fit : ∀ v ∈ (p.o a.backend q).1, bitsOK p.W v)
      (tail : Safe t (a.atCall p q)) : Safe f a
  | finish {t} {a : Point S} {e} (len : ⌊val a.mem e⌋₊ ≤ p.K)
      (checked : audit p.x a.past (data a.mem ⌊val a.mem e⌋₊)) :
      Safe (.exec (.finish e)::t) a

def Inv (u : Cursor) (b : S) := Safe p u.current.todo ⟨u.current.mem,u.past,b⟩

theorem enabled {a : Point S} {t : List Frame} (h : Safe p t a) :
    Enabled p.K p.W p.x (a.cursor t) := by
  have d : step p.K p.W (a.cursor t).current ≠ .error := by
    cases h with
    | internal go => rw [go];simp
    | external go => rw [go];simp
    | finish l => simp [Point.cursor,step,dispatch,l]
  have r : ∀ y, step p.K p.W (a.cursor t).current = .result y → audit p.x a.past y := by
    intro y hy
    cases h with
    | internal go => rw [go] at hy;contradiction
    | external go => rw [go] at hy;contradiction
    | finish l h =>
      simp only [Point.cursor,step,dispatch,l,↓reduceIte,Event.result.injEq] at hy
      exact hy ▸ h
  cases t with
  | nil => exact False.elim (d rfl)
  | cons f fs =>
    cases f with
    | exec c =>
      cases c <;> simp [Point.cursor,Enabled,step,dispatch] at d r ⊢ <;>
        first | exact d | simp_all
    | iter => trivial

def seed (b : S) : Point S := ⟨(initial p.K p.x).current.mem,[],b⟩

def simulation {b : S} (g : Safe p [.exec solver] (seed p b)) :
    Simulation p.K p.W p.x p.o b where
  inv := Inv p
  initialOK := g
  ready := by
    rintro ⟨⟨t,m⟩,l⟩ s h
    exact enabled p h
  internal := by
    rintro ⟨⟨t,m⟩,l⟩ s v h hv
    change Safe p t ⟨m,l,s⟩ at h
    change step p.K p.W ⟨t,m⟩ = .next v at hv
    cases h with
    | internal go prev back tail =>
      simp only [Point.cursor,hv,Event.next.injEq] at go
      subst v
      simp only at prev back
      unfold Inv
      simp only
      rw [← prev,← back]
      exact tail
    | external go => simp [Point.cursor,hv] at go
    | finish len => simp [step,dispatch,len] at hv
  external := by
    rintro ⟨⟨t,m⟩,l⟩ s q v h hv
    change Safe p t ⟨m,l,s⟩ at h
    change step p.K p.W ⟨t,m⟩ = .ask q v at hv
    cases h with
    | internal go => simp [Point.cursor,hv] at go
    | external go len fit tail =>
      simp only [Point.cursor,hv,Event.ask.injEq] at go
      obtain ⟨rfl,rfl⟩ := go
      rename_i ts
      refine ⟨⟨⟨ts,⟨m.heap,(p.o s q).1⟩⟩,(q,(p.o s q).1)::l⟩,?_,tail⟩
      change (p.o s q).1.length ≤ p.K at len
      change ∀ w ∈ (p.o s q).1, bitsOK p.W w at fit
      simp [replyTo,respond,len,List.all_eq_true.mpr fit]
    | finish len => simp [step,dispatch,len] at hv

end FixedPoint.Online.Proof
