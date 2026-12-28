import FixedPoint.FiniteResources

/-! Scalar initialization for the finite game. Use comparisons to obtain
each integer parameter, including the sign and ellipsoid loop bounds. -/
noncomputable section
namespace FixedPoint
open EAH Real

def EAH.callScan (n : ℕ) (ζ : ℝ) :=
  Scalar.ceiling (2 * (n:ℝ) * (n+1) * log (radius n / tolerance n ζ))

theorem EAH.callScan_eq (n : ℕ) (ζ : ℝ) :
    (callScan n ζ).val+1 = calls n ζ ∧ (callScan n ζ).ops ≤ 3*calls n ζ+2 := by
  rw [callScan,Scalar.ceiling_eq]
  exact ⟨rfl,Nat.add_le_add_right (Nat.mul_le_mul_left 3 (Nat.le_succ _)) 2⟩

namespace Problem
variable {J : Type} [Fintype J] [Nonempty J] (P : Problem J)

def initScans :=
  let d := Fintype.card J
  let D := (Fintype.card (Hyp J):ℝ)
  let c := (P.S:ℝ)*(P.S+1)+1
  (Scalar.ceiling (4*P.p)).ops +
  (Scalar.ceiling (logb 2 (1/P.ζ))).ops +
  (Scalar.ceiling (logb 2 P.B + logb 2 (1/P.ζ)/(P.p-1))).ops +
  (Scalar.ceiling ((16*P.L^2)^(1/(P.p-1) : ℝ))).ops +
  (Scalar.floor (5*P.H*P.B*P.K)).ops +
  (Scalar.floor (8*P.H*P.B*P.N)).ops +
  (Scalar.ceiling (logb 2 (1/(P.ζ/d/c)))).ops +
  (Scalar.floor (d*log (1/P.ρ)/gain)).ops +
  (Scalar.floor (12*D*((d:ℝ)*P.ne)^2)).ops +
  (callScan P.nf P.ζ).ops + (callScan P.outerDim P.ζ).ops

theorem coarseParams : ⌈4*P.p⌉₊ ≤ P.nc ∧ P.factor ≤ P.nc := by
  have h : P.K ≤ 5*P.H*P.B*P.K := le_mul_of_one_le_left (by linarith [P.K_four])
    (one_le_mul_of_one_le_of_one_le (by linarith [P.H_one]) (by linarith [P.B_four]))
  refine ⟨Nat.le_floor (P.K_ge.trans h),Nat.le_floor (le_trans ?_ h)⟩
  exact le_mul_of_one_le_left (Nat.cast_nonneg _) (by linarith [P.B_four])

theorem initScans_le : 512 + P.initScans ≤ P.setup := by
  obtain ⟨hb,hk⟩ := P.coarseParams
  have a : P.S+P.H+P.nc+P.ne+P.bisections+P.Nf+P.Nc+P.budget ≤ P.axes := by
    have h := Nat.mul_le_mul_left P.budget (show 1 ≤ P.knots by unfold knots;omega)
    unfold axes
    omega
  have f : (callScan P.nf P.ζ).ops ≤ 3*P.Nf+2 := (callScan_eq _ _).2
  have g : (callScan P.outerDim P.ζ).ops ≤ 3*P.Nc+2 := (callScan_eq _ _).2
  simp only [setup,initScans,Scalar.ceiling_eq,Scalar.floor_eq]
  unfold S H nc ne bisections budget Params.degree Params.depth Tmw at a
  unfold nc at hb hk
  unfold factor Params.factor at hk
  unfold spins Bang.flipBudget
  omega

end Problem
end FixedPoint
