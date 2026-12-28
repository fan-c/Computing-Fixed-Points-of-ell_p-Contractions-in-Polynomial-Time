import FixedPoint.RationalSolution

noncomputable section
open Finset
namespace FixedPoint.One.Paper

/-- One optimal law and the whole coordinate sweep in the ordinary-LP adapter. -/
structure Batch where
  cols : ℕ
  rows : ℕ
  calls : ℕ

def batch (A : Type) [Fintype A] (d : ℕ) : Batch :=
  ⟨Fintype.card A,Simplex.rows (Fintype.card A) d,
    1 + Simplex.sweepCalls (univ : Finset A).toList⟩

def Batch.fits (d : ℕ) (b : Batch) :=
  b.cols ≤ poolLimit d ∧ b.rows = 2*b.cols + d + 2 ∧ b.calls = 1 + b.cols

def allFit (d : ℕ) (l : List Batch) := ∀ b ∈ l, b.fits d

theorem allFit.calls {d : ℕ} {l : List Batch} (h : allFit d l) :
    (l.map Batch.calls).sum ≤ l.length*(1+poolLimit d) := by
  induction l with
  | nil => simp
  | cons b l ih =>
    obtain ⟨x,_,z⟩ := h b (by simp)
    have a := ih fun t ht => h t (List.mem_cons_of_mem b ht)
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
    omega

variable {J : Type} [Fintype J] [Nonempty J] [DecidableEq J] {P : Input J}
  (O : Simplex.Solver) (Y : Feed P)
  (a : Plan) (o : Operator J) (hd : a.d = Fintype.card J) (ok : a.Safe o.tolerance)

/-- Widths use the actual previous positive support, including repeated
columns. This list is written in reverse chronological order. -/
def batches : (n : ℕ) → n ≤ a.K → List Batch
  | 0, _ => []
  | n+1, h =>
    let z := walk a o hd ok (fromSolver O) n (by omega)
    batch (Sign J × z.c.A) (Fintype.card J) :: batches n (by omega)

theorem batches_spec (n : ℕ) (hn : n ≤ a.K) :
    let l := batches O a o hd ok n hn
    l.length = n ∧ allFit (Fintype.card J) l ∧
      (l.map Batch.cols).sum = (walk a o hd ok (fromSolver O) n hn).queries := by
  induction n with
  | zero => exact ⟨rfl,by simp [allFit,batches],rfl⟩
  | succ n ih =>
    obtain ⟨l,t,w⟩ := ih (by omega)
    let z := walk a o hd ok (fromSolver O) n (by omega)
    simp only [batches,List.length_cons,l,List.map_cons,List.sum_cons,w,walk]
    refine ⟨trivial,?_,Nat.add_comm _ _⟩
    intro b h
    rcases List.mem_cons.mp h with rfl|hb
    · refine ⟨?_,rfl,congrArg (1+·) (Simplex.prune_calls _)⟩
      change Fintype.card (Sign J × z.c.A) ≤ _
      rw [Fintype.card_prod,show Fintype.card (Sign J) = 2*Fintype.card J by simp [Sign,mul_comm]]
      exact Nat.mul_le_mul_left _ z.small
    · exact t _ hb

def oneBill (w : J → Axis) :=
  batches O (plan P) (transformed Y w) rfl Y.safe (plan P).K le_rfl

inductive Billed : (J → Axis) → ℕ → ℕ → (J → ℝ) → List Batch → Prop where
  | done {w} (i) (h : check (fromSolver O) Y w i) :
    Billed w 1 (charge (fromSolver O) Y w) ((play (fromSolver O) Y w).x i) (oneBill O Y w)
  | next {w n q x l} (h : (play (fromSolver O) Y w).missed)
      (rest : Billed (play (fromSolver O) Y w).nextAxis n q x l) :
    Billed w (n+1) (charge (fromSolver O) Y w+q) x (oneBill O Y w ++ l)

theorem Trace.bill {w n q x} (r : Trace (fromSolver O) Y w n q x) :
    ∃ l, Billed O Y w n q x l ∧ l.length = n*(plan P).K ∧
      allFit (Fintype.card J) l ∧ (l.map Batch.cols).sum ≤ q := by
  induction r with
  | @done w i h =>
    obtain ⟨a,b,c⟩ := batches_spec O (plan P) (transformed Y w) rfl Y.safe _ le_rfl
    exact ⟨_,.done i h,by rw [one_mul];exact a,b,c.le.trans (Nat.le_add_right _ _)⟩
  | @next w n q x h rest ih =>
    obtain ⟨l,t,z,u,v⟩ := ih
    obtain ⟨a,b,c⟩ := batches_spec O (plan P) (transformed Y w) rfl Y.safe _ le_rfl
    refine ⟨_,.next h t,?_,?_,?_⟩
    · rw [List.length_append,z,Nat.succ_mul,add_comm]
      exact congrArg (n*(plan P).K + ·) a
    · intro i hi
      exact (List.mem_append.mp hi).elim (fun e => b _ e) (fun e => u _ e)
    · rw [List.map_append,List.sum_append]
      exact Nat.add_le_add (c.le.trans (Nat.le_add_right _ _)) v

end FixedPoint.One.Paper

namespace FixedPoint.Review
open One.Paper RatGame

variable {J : Type} [Fintype J] [Nonempty J] [DecidableEq J]

/-- In the signed branch expand every basic solve into the ordinary solver
calls of its actual sweep. In the other branch the ledger already charges all
recoveries in the implemented ellipsoid. -/
def ordinary (O : Arrays.Backend) (u : Mode) (I : Instance J) (r : Answer J) : Prop :=
  if h : I.p = 1 then
    let P := I.signed h
    let Y := signedFeed P u
    let z := One.Paper.solve (fromSolver O.oracle.simplex) Y
    ∃ l, Billed O.oracle.simplex Y (fun _ => Axis.start) z.n r.queries r.x l ∧
      l.length = r.programs ∧ allFit (Fintype.card J) l ∧
      (l.map Batch.cols).sum ≤ r.queries ∧
      (l.map Batch.calls).sum ≤ rounds P*(plan P).K*(1+One.poolLimit (Fintype.card J))
  else limits I r

theorem viaLP_ordinary (O : Arrays.Backend) (u : Mode) (I : Instance J) :
    ordinary O u I (viaLP O u I) := by
  unfold ordinary
  split
  · next h =>
    let P := I.signed h
    let Y := signedFeed P u
    let L := fromSolver O.oracle.simplex
    let z := One.Paper.solve L Y
    obtain ⟨l,b,k,a,c⟩ := One.Paper.Trace.bill O.oracle.simplex Y z.trace
    simp only [viaLP,run,dif_pos h]
    exact ⟨l,b,k,a,c,a.calls.trans (Nat.mul_le_mul_right _
      (k.le.trans (endpoint L Y).2.2.2.1))⟩
  · exact (verified (fromSolver O.oracle.simplex) (bridge O.oracle) u I).2.2

theorem solution_costs (u : Mode) (I : Instance J)
    (p : I.p ∈ Q) (e : I.ε ∈ Q) (m : RationalMap u I) :
    let r := solution u I
    InCube r.x ∧ (∀ j, r.x j ∈ Q) ∧ dp I.p (I.F r.x) r.x ≤ I.ε ∧ limits I r ∧
      ordinary rational_solver.choose u I r := by
  obtain ⟨x,q,b,a⟩ := solution_spec u I p e m
  exact ⟨x,q,b,a,viaLP_ordinary _ u I⟩

end FixedPoint.Review
