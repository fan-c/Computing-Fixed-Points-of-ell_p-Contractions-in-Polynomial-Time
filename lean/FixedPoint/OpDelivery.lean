import FixedPoint.OpExecute

noncomputable section
open Finset
namespace FixedPoint.Tariff
open One.Paper

variable {b : Size} {R S : Ports} {P T : Ports → Type}
  {n q l k u v : ℕ} {I : Type}

def extend (R : Ports) (values : I → ℝ) : Ports :=
  fun x => R x ⊕ {i // values i = x}

def Store.grow (m : Store R) (values : I → ℝ) (r : ∀ i, values i ∈ Q) :
    Store (extend R values) where
  get i := Sum.elim (fun a => m.get a) (fun a => values a.val) i
  valid i := by
    cases i with
    | inl a => exact m.valid a
    | inr a => exact a.property
  rational i := by
    cases i with
    | inl a => exact m.rational a
    | inr a => exact a.property ▸ r a.val

/-- A finite family of computed cells. The output can only alias
an old reference or one of these new cells. -/
structure Cells (R : Ports) (P : Ports → Type) (n : ℕ) where
  key : Type
  [finite : Fintype key]
  value : key → ℝ
  rat : ∀ i, value i ∈ Q
  ops : ℕ
  writes : Fintype.card key ≤ ops
  budget : ops ≤ n
  emit : ∀ S, R ⊑ₚ S → (∀ i, value i ∈ₚ S) → P S

attribute [instance] Cells.finite

def Batch.execute (a : Batch b R n P) (m : Store R) : Cells R P n := by
  induction a with
  | scalar e =>
    let z := e.execute m
    exact ⟨Unit,fun _ => z.val,fun _ => (e.execute_spec m).2.2,z.ops+1,
      by simp, Nat.succ_le_succ z.fits,fun _ _ h => z.same ▸ h ()⟩
  | both _ _ a c =>
    refine ⟨a.key ⊕ c.key,Sum.elim a.value c.value,?_,a.ops+c.ops,?_,
      Nat.add_le_add a.budget c.budget,fun S h u => ⟨a.emit S h (fun i => u (.inl i)),
        c.emit S h (fun i => u (.inr i))⟩⟩
    · rintro (i|i)
      · exact a.rat i
      · exact c.rat i
    · rw [Fintype.card_sum];exact Nat.add_le_add a.writes c.writes
  | @many I inst z p _ u =>
    refine ⟨Σ i, (u i).key,fun i => (u i.1).value i.2,fun i => (u i.1).rat i.2,
      ∑ i, ((u i).ops+1),?_,?_,fun S h t i => (u i).emit S h (fun j => t ⟨i,j⟩)⟩
    · rw [Fintype.card_sigma]
      exact sum_le_sum fun i _ => (u i).writes.trans (Nat.le_succ _)
    · exact (sum_le_sum (s:=univ) (fun i _ => Nat.succ_le_succ (u i).budget)).trans (by simp)
  | weaken _ f a =>
    exact ⟨a.key,a.value,a.rat,a.ops,a.writes,a.budget,fun S h t => f S h (a.emit S h t)⟩
  | pad _ h a => exact ⟨a.key,a.value,a.rat,a.ops,a.writes,a.budget.trans h,a.emit⟩

/-- Actual output references and a running meter. An external service
can bill its full reservation. -/
structure Delivery (R : Ports) (P : Ports → Type) (n q l : ℕ) where
  frame : Ports
  old : R ⊑ₚ frame
  memory : Store frame
  out : P frame
  work : ℕ
  evals : ℕ
  lps : ℕ
  work_le : work ≤ n
  evals_le : evals ≤ q
  lps_le : lps ≤ l

def Cells.commit (a : Cells R P n) (m : Store R) : Delivery R P n 0 0 :=
  ⟨extend R a.value,fun i => .inl i,m.grow a.value a.rat,
    a.emit _ (fun i => .inl i) (fun i => .inr ⟨i,rfl⟩),
    a.ops,0,0,a.budget,le_rfl,le_rfl⟩

def Delivery.join (a : Delivery R P n q l) (z : Delivery a.frame T k u v) :
    Delivery R T (n+k) (q+u) (l+v) :=
  ⟨z.frame,fun i => z.old (a.old i),z.memory,z.out,
    a.work+z.work,a.evals+z.evals,a.lps+z.lps,Nat.add_le_add a.work_le z.work_le,
    Nat.add_le_add a.evals_le z.evals_le,Nat.add_le_add a.lps_le z.lps_le⟩

abbrev Handler (A : Service) := ∀ {R P n q l}, A R P n q l → Store R → Delivery R P n q l

variable {A : Service}

def Run.execute (g : Run b A R n q l P) (service : Handler A) (m : Store R) :
    Delivery R P n q l := by
  induction g with
  | done p => exact ⟨_,Widen.id,m,p,0,0,0,le_rfl,le_rfl,le_rfl⟩
  | @inspect R n q l P p i _ _ y z =>
    let a := if t : m.get i = 1 then y (by simpa [Store.valid,flag] using t) m
      else z (fun e => t (by simp [Store.valid,flag,e])) m
    exact ⟨a.frame,a.old,a.memory,a.out,a.work+1,a.evals,a.lps,Nat.succ_le_succ a.work_le,
      a.evals_le,a.lps_le⟩
  | table t _ next =>
    let a := (t.execute m).commit m
    simpa only [Nat.zero_add] using a.join (next a.frame a.old a.out a.memory)
  | call t _ next =>
    let a := service t m
    exact a.join (next a.frame a.old a.out a.memory)
  | reserve _ hq hl next =>
    let a := next m
    exact ⟨a.frame,a.old,a.memory,a.out,a.work,a.evals,a.lps,a.work_le,
      a.evals_le.trans hq,a.lps_le.trans hl⟩
  | pad _ h next =>
    let a := next m
    exact ⟨a.frame,a.old,a.memory,a.out,a.work,a.evals,a.lps,a.work_le.trans h,
      a.evals_le,a.lps_le⟩

theorem Run.execute_spec (g : Run b A R n q l P) (service : Handler A) (m : Store R) :
    let z := g.execute service m
    Rational z.frame ∧ z.work ≤ n ∧ z.evals ≤ q ∧ z.lps ≤ l :=
  ⟨(g.execute service m).memory.rational,(g.execute service m).work_le,
    (g.execute service m).evals_le,(g.execute service m).lps_le⟩

end FixedPoint.Tariff
