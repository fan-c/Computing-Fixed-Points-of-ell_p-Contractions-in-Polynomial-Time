import FixedPoint.CoarseBudget
import FixedPoint.FiniteSetup

/-! Public resource counts for the measured loops. The cut and response
loops use rectangular allocations, including any unused tail after a hit.
Each LP invocation has a separate matrix allowance. -/
noncomputable section
namespace FixedPoint
variable {J : Type} [Fintype J] [Nonempty J] [DecidableEq J] {P : Problem J}

def Driver.Output.charge {b : State J} (r : Driver.Output P b) :=
  512 + P.initScans + (r.profileCharge + r.rounds*P.postWork) +
    r.rounds*P.Nc*P.coarseWork + r.rounds*P.Nc*P.Nf*P.fineWork +
    r.programs * Cost.matrix P.cols P.rows

theorem finite_charges (O : EAH.Oracle) (P : Problem J) :
    let r := finiteRun O P
    InCube r.x ∧ dp P.p (P.F₀ r.x) r.x ≤ P.ε ∧
    (r.queries:ℝ) ≤ P.bound 740 ∧ (r.programs:ℝ) ≤ P.bound 742 ∧
    (P.cols:ℝ) ≤ P.bound 368 ∧ (P.rows:ℝ) ≤ P.bound 369 ∧
    r.charge ≤ P.arithmetic r.rounds ∧ (r.charge:ℝ) ≤ P.bound 2233 := by
  intro r
  obtain ⟨hx,hr,hq,hp,hc,hs,ha⟩ := finite_resources O P
  have nl : r.programs ≤ P.recoveries r.rounds := by
    unfold Problem.recoveries
    rw [Nat.add_comm (1+P.Nc)]
    exact r.l_ok
  have h : r.charge ≤ P.arithmetic r.rounds := by
    unfold Driver.Output.charge Problem.arithmetic
    have a := P.initScans_le
    have b := finite_profile_charge O P
    exact Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add_right
      (Nat.add_le_add a b) _) _) (Nat.mul_le_mul_right _ nl)
  exact ⟨hx,hr,hq,hp,hc,hs,h,(Nat.cast_le.mpr h).trans ha⟩

end FixedPoint
