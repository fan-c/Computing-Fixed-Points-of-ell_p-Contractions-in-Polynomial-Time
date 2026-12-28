import Legacy.TMScalar

/-! Composition on an append-only binary heap. The trailing stream
quantifier prevents a subroutine from reading any subsequent replies. -/
noncomputable section
namespace FixedPoint.TM
open Bits Tariff
variable {b : Size} {D : Band b} {n m i j : ℕ} {h t : Tape} {P Q : Ports → Type}

def traffic (bus : List Packet) := (bus.map fun p => p.request.length+p.answer.length).sum
@[simp] theorem traffic_app (u v : List Packet) :
    traffic (u++v) = traffic u + traffic v := by simp [traffic]

abbrev Bank (D : Band b) (h : Tape) (i : ℕ) := Located (Ref (D.W 32) h) (D.W i)

def widen (v : i ≤ j) : Bank D h i ⊑ₚ Bank D h j :=
  fun p => ⟨p.1,⟨p.2.down.up (D.mono v)⟩⟩

structure Trace (D : Band b) (h : Tape) (n : ℕ) where
  ops : List Op
  bus : List Packet
  out : Tape
  extendsHeap : ∃ d, out = h ++ d
  correct : ∀ z, run (D.W 32) ops ⟨h,[],bus ++ z⟩ = some ⟨out,[],z⟩
  visits : work ops ≤ 2*n
  room : out.length ≤ h.length + (b.H+1)*n*span (D.W 32)
  channel : traffic bus ≤ 4*((b.H+1)*n*span (D.W 32))
  tags : ∀ p ∈ bus, p.tag ≤ 7

namespace Trace

def empty : Trace D h 0 :=
  ⟨[],[],h,⟨[],by simp⟩,fun _ => rfl,by simp,by simp,by simp [traffic],by simp⟩

def pad (a : Trace D h n) (e : n ≤ m) : Trace D h m :=
  ⟨a.ops,a.bus,a.out,a.extendsHeap,a.correct,a.visits.trans (by omega),a.room.trans (by gcongr),
    a.channel.trans (by gcongr),a.tags⟩

def join (a : Trace D h n) (c : Trace D a.out m) : Trace D h (n+m) := by
  refine ⟨a.ops++c.ops,a.bus++c.bus,c.out,?_,?_,?_,?_,?_,?_⟩
  · obtain ⟨u,f⟩ := a.extendsHeap
    obtain ⟨v,g⟩ := c.extendsHeap
    exact ⟨u++v,by rw [g,f,List.append_assoc]⟩
  · intro z;rw [List.append_assoc,run_app,a.correct];exact c.correct z
  · rw [work_app];have := a.visits;have := c.visits;omega
  · rw [mul_add,add_mul];have := a.room;have := c.room;omega
  · rw [traffic_app,mul_add,add_mul];have := a.channel;have := c.channel;omega
  · intro p e;exact (List.mem_append.mp e).elim (a.tags p) (c.tags p)

def lift (a : Trace D h n) {W : ℕ} : Ref W h ⊑ₚ Ref W a.out := by
  let d := a.extendsHeap.choose
  have e : a.out = h++d := a.extendsHeap.choose_spec
  rw [e]
  intro x p; exact Ref.keep d p

def forward (a : Trace D h n) (v : i ≤ j) : Bank D h i ⊑ₚ Bank D a.out j :=
  fun p => ⟨a.lift p.1,⟨p.2.down.up (D.mono v)⟩⟩

def write {x : ℝ} (a : Expr (D.W 32) h n x) : Trace D h (n+1) := by
  refine ⟨a.ops++[.save],[],h++pack (D.W 32) a.val,⟨_,rfl⟩,?_,?_,?_,by simp [traffic],by simp⟩
  · intro z;simp [run_app,a.correct,run,step]
  · simp only [work_app,work_cons,work_nil,cost];have := a.limit;omega
  · rw [List.length_append,pack_len]
    exact Nat.add_le_add_left (Nat.le_mul_of_pos_left _ (by positivity)) _

def test {p : Prop} (a : Ref (D.W 32) h (flag p)) (yes : Bool)
    (v : yes = true ↔ p) : Trace D h 1 := by
  refine ⟨[.load a.offset,.check yes],[],h,⟨[],by simp⟩,?_,by simp [cost],by simp,
    by simp [traffic],by simp⟩
  intro z
  obtain ⟨q,e,g⟩ := a.valid.1
  have eq : q = (if yes then 1 else 0) := by
    cases yes <;> simp [flag,← v] at g ⊢ <;> exact_mod_cast g
  have ok : widthOK (D.W 32) q := by
    rw [eq];split <;> simp [widthOK,Nat.one_le_pow]
  have t : step (D.W 32) (.load a.offset) ⟨h,[],z⟩ = some ⟨h,[q],z⟩ := by simp [step,e,push,ok]
  simp only [List.nil_append,run,t,Option.bind_some];simp [step,eq]

end Trace

/-- The only locations a continuation may use are in the resulting bank.
Reindexing the ports does not perform a value search. -/
structure Build (D : Band b) (h : Tape) (n j : ℕ) (P : Ports → Type) where
  tr : Trace D h n
  emit : ∀ T, Bank D tr.out j ⊑ₚ T → P T

namespace Build

def pad (a : Build D h n j P) (u : n ≤ m) : Build D h m j P :=
  ⟨a.tr.pad u,a.emit⟩

def up (a : Build D h n i P) (v : i ≤ j) : Build D h n j P :=
  ⟨a.tr,fun _ y => a.emit _ (fun p => y (widen v p))⟩

def pair (a : Build D h n j P) (c : Build D a.tr.out m j Q) :
    Build D h (n+m) j (fun S => P S × Q S) :=
  ⟨a.tr.join c.tr,fun T y => ⟨a.emit T (fun p => y (c.tr.forward le_rfl p)),c.emit T y⟩⟩

def reset (a : Build D h n j P) (u : Packed D i P) (zip : Zip P) : Build D h n i P :=
  ⟨a.tr,fun _ y => zip _ _ _ (a.emit _ Widen.id) (u _ Widen.id).some
    (fun v z => y ⟨v.1,z⟩)⟩

variable {I : Type} {F : I → Ports → Type}

def walk (ids : List I) (body : ∀ x t, (Ref (D.W 32) h ⊑ₚ Ref (D.W 32) t) → Build D t n j (F x)) :
    Build D h (ids.length*n) j (fun S => ∀ x ∈ ids, F x S) := by
  induction ids generalizing h with
  | nil =>
    exact ⟨Trace.empty.pad (by simp),fun _ _ _ e => False.elim (by simp at e)⟩
  | cons i is ih =>
    let a := body i h Widen.id
    let c := ih (h:=a.tr.out) fun x t p => body x t (fun v => p (a.tr.lift v))
    let z := (a.pair c).pad (m:=(i::is).length*n) (by rw [List.length_cons,add_mul];omega)
    refine ⟨z.tr,fun S y x e => ?_⟩
    by_cases eq : x = i
    · subst x;exact (z.emit S y).1
    · exact (z.emit S y).2 x ((List.mem_cons.mp e).resolve_left eq)

def order (I : Type) [Fintype I] := List.ofFn (Fintype.equivFin I).symm

theorem covers [Fintype I] (x : I) : x ∈ order I :=
  List.mem_ofFn.mpr ⟨_,(Fintype.equivFin I).symm_apply_apply x⟩

@[simp] theorem order_len [Fintype I] : (order I).length = Fintype.card I := by
  simp [order]

def many [Fintype I]
    (body : ∀ x t, (Ref (D.W 32) h ⊑ₚ Ref (D.W 32) t) → Build D t n j (F x)) :
    Build D h (Fintype.card I*n) j (fun S => ∀ x, F x S) := by
  let a := (walk (order I) body).pad (m:=Fintype.card I*n) (by simp)
  exact ⟨a.tr,fun S y x => a.emit S y x (covers x)⟩

end Build
end FixedPoint.TM
