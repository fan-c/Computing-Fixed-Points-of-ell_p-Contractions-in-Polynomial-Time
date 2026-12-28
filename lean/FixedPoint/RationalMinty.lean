import FixedPoint.RationalTest

noncomputable section
open Finset Real
namespace FixedPoint.RatGame.Data

variable {J : Type} [Fintype J] [Nonempty J] (P : Data J)

/-- The reported residual is paired directly with the true field.
Absorb the oracle error into the slack in the contraction towards y. -/
theorem rejected {x s y} (hx : InCube x) (hs : InCube s) (fixed : P.F s = s)
    (fail : ¬P.test x) (hy : P.close s y) :
    P.μ ≤ ∑ j, P.residual x j * V (P.p-1) (y j - x j) := by
  have hr : (Fintype.card J:ℝ)*P.ρ ≤ P.γ*P.ε/1024 := by
    have h := Problem.d_one (J := J)
    unfold Problem.ρ;field_simp;exact le_rfl
  have hys := (dp_bound P.hp.le P.rho_pos.le hy).trans hr
  have ht := P.contraction hx hs
  rw [fixed] at ht
  have hcontr : dp P.p (P.H x) s ≤ (1-P.γ)*dp P.p x s + P.z := by
    linarith [P.error hx,dp_tri P.hp.le (P.H x) (P.F x) s]
  have hxs : P.ε/7 < dp P.p x s := by
    have q := dp_tri P.hp.le (P.H x) s x
    rw [dp_comm P.p s x] at q
    linarith [mul_nonneg P.gamma_pos.le (dp_nonneg P.p x s),P.z_small,
      (P.diagnose hx).2 fail,P.hε]
  have e := dp_tri P.hp.le x y s
  rw [dp_comm P.p x y] at e
  have hA : P.ε/8 < dp P.p y x := by
    linarith [mul_le_of_le_one_left P.hε.le P.gamma_bound,P.hε]
  have hyf : dp P.p y (P.H x) ≤ (1-P.γ/2)*dp P.p y x := by
    have g := dp_tri P.hp.le y s (P.H x)
    rw [dp_comm P.p s (P.H x)] at g
    linarith [mul_le_mul_of_nonneg_left e (sub_nonneg.mpr P.gamma_bound),
      mul_nonneg P.gamma_pos.le (dp_nonneg P.p y s),mul_lt_mul_of_pos_left hA P.gamma_pos,
      P.z_le,mul_pos P.gamma_pos P.hε]
  have hdot : (∑ j, P.residual x j * V (P.p-1) (y j-x j)) =
      dp P.p y x ^ P.p - ∑ j, (y j-P.H x j) * V (P.p-1) (y j-x j) := by
    rw [dp_pow P.pp,← sum_sub_distrib]
    apply sum_congr rfl
    intro j _
    rw [← mul_V P.hp,residual]
    ring
  have hp := P.hε
  apply P.mu_le.trans
  apply (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (by positivity) hA.le P.pp.le) (half_pos P.gamma_pos).le).trans
  rw [hdot,P.power_id (dp_nonneg _ _ _)]
  have hb := (field_holder P.hp x y (P.H x)).trans
    (mul_le_mul_of_nonneg_right hyf (Real.rpow_nonneg (dp_nonneg P.p y x) (P.p-1)))
  linarith

def bits := ⌈logb 2 (16*(Fintype.card J:ℝ)^2/P.μ)⌉₊

theorem precision : 2*(Fintype.card J:ℝ)*(1/2:ℝ)^P.bits ≤ P.z := by
  have d := Problem.d_one (J := J)
  have u := P.mu_pos
  have e := (Real.logb_le_iff_le_rpow (by norm_num : (1:ℝ)<2)
    (by positivity : 0 < 16*(Fintype.card J:ℝ)^2/P.μ)).mp (Nat.le_ceil _)
  rw [Real.rpow_natCast,div_le_iff₀ u] at e
  rw [div_pow,one_pow,← mul_div_assoc,div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ (by linarith : (0:ℝ)<Fintype.card J)
  rw [← mul_assoc _ P.z,P.dz,bits]
  linarith

end FixedPoint.RatGame.Data
