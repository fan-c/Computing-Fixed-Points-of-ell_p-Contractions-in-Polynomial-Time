import Legacy.Shared

/-! Exact-real execution with an ordinary LP backend. The report reads
all three counts directly from one trace. Capacities are uniform over
every LP including coordinate reductions. -/
noncomputable section
namespace FixedPoint
namespace RealRun

structure Output (J : Type) where
  x : J → ℝ
  columns : ℕ
  rows : ℕ
  trace : Bill

variable {J : Type}

def Output.report (y : Output J) : Report J :=
  ⟨y.x,y.trace.queries,y.trace.programs,y.columns,y.rows,y.trace.ops⟩

variable [Fintype J] [Nonempty J] [DecidableEq J] (O : Arrays.Backend)

def signed (P : One.Input J) : Output J :=
  let z := One.Machine.solve O.oracle.simplex P.exactEvaluator
  let d := Fintype.card J
  let k := 1 + (Initialize.Endpoint.signed d P.ε).ops + (Shared.signed d P.γ P.τ₀).ops
  ⟨z.x,P.columns,P.rows,.seq (.work .setup k) z.bill.val⟩

def finite (P : Problem J) : Output J :=
  let z := finiteRun O.oracle P
  let k := 1 + (Initialize.finite (Fintype.card J) P.p P.ε).ops + (Shared.games P).ops
  ⟨z.x,P.cols,P.rows,.seq (.work .setup k) z.visits.replay⟩

def solve (I : Instance J) :=
  if h : I.p = 1 then signed O (I.signed h) else finite O (I.finite h)

def Accounts (y : Output J) (r : Report J) :=
  y.x = r.x ∧ y.trace.queries = r.queries ∧ y.trace.programs = r.programs ∧
  y.columns = r.columns ∧ y.rows = r.rows ∧ y.trace.fits y.columns y.rows ∧
  y.trace.ops ≤ r.scalarSlots

theorem signed_trace (P : One.Input J) :
    let z := One.Machine.solve O.oracle.simplex P.exactEvaluator
    Accounts (signed O P)
      ⟨z.x,z.queries,z.programs,P.columns,P.rows,
        512 + P.scans + z.ops + z.programs*Cost.matrix P.columns P.rows⟩ := by
  intro z
  have b : z.bill.val.Check P.columns P.rows z.queries z.programs z.ops := z.bill.property
  have h := Initialize.signed_ops P
  refine ⟨rfl,?_,?_,rfl,rfl,⟨trivial,b.shape⟩,?_⟩
  · exact (Nat.zero_add _).trans b.queries
  · exact (Nat.zero_add _).trans b.programs
  · dsimp only [signed,z,Bill.ops]
    rw [h,Shared.signed_cost]
    dsimp only [z] at b
    have := b.scalar
    omega

theorem finite_trace (P : Problem J) :
    let z := finiteRun O.oracle P
    Accounts (finite O P) ⟨z.x,z.queries,z.programs,P.cols,P.rows,z.charge⟩ := by
  intro z
  have b := z.visits.accounting
  refine ⟨rfl,?_,?_,rfl,rfl,⟨trivial,b.shape⟩,?_⟩
  · exact (Nat.zero_add _).trans b.queries
  · exact (Nat.zero_add _).trans b.programs
  · dsimp only [finite,z,Driver.Output.charge,Bill.ops]
    rw [Initialize.finite_ops]
    have := Shared.game_cost P
    have hb := b.scalar
    dsimp only [z] at hb
    omega

theorem checked (I : Instance J) : Accounts (solve O I) (I.run O.oracle) := by
  by_cases h : I.p = 1
  · rw [solve,Instance.run,dif_pos h,dif_pos h]
    exact signed_trace O (I.signed h)
  · rw [solve,Instance.run,dif_neg h,dif_neg h]
    exact finite_trace O (I.finite h)

/-- One deterministic execution, including early returns and recovery.
'cost' unfolds to the explicit exponents at p = 1 and p > 1. -/
theorem headline (I : Instance J) :
    let y := solve O I
    InCube y.x ∧ dp I.p (I.F y.x) y.x ≤ I.ε ∧
      y.trace.fits y.columns y.rows ∧ I.cost y.report := by
  intro y
  obtain ⟨pt,q,l,col,row,sizes,k⟩ := checked O I
  obtain ⟨hx,hr,hc⟩ := Arrays.run_spec I O
  unfold y
  refine ⟨pt.symm ▸ hx,?_,sizes,?_⟩
  · rw [pt];exact hr
  · dsimp only [Output.report,Instance.cost] at hc ⊢
    rw [q,l,col,row]
    by_cases h : I.p = 1 <;> simp only [h,if_true,if_false] at hc ⊢ <;> rcases hc with ⟨a,b,c,d,e⟩ <;>
      exact ⟨a,b,c,d,(Nat.cast_le.mpr k).trans e⟩

end RealRun
end FixedPoint
