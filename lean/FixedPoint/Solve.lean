import FixedPoint.ExactLayout
import FixedPoint.Geometry

/-! The two EAH calls and the step-weight analysis, with the LP, geometry
and partition interfaces instantiated. -/
noncomputable section
namespace FixedPoint
variable {J : Type} [Fintype J] [Nonempty J] [DecidableEq J]

theorem solve (P : Problem J) :
    ∃ t ≤ P.budget, ∃ x, Path P P.start t x ∧ InCube x ∧ dp P.p (P.F₀ x) x ≤ P.ε := by
  apply main P (EAH.geometry P.zeta_pos) EAH.exact_lp
  intro b
  obtain ⟨s,_,_⟩ := layout_exists P b
  exact ⟨s⟩

end FixedPoint
