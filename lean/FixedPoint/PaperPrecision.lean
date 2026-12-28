import FixedPoint.PaperController

noncomputable section
open Finset Real
namespace FixedPoint.One.Paper

namespace Plan
variable (a : Plan)

def required := max (16*a.d/(a.h*(1-a.time a.K))) (16*a.d/a.δ)
def bits := ⌈logb 2 a.required⌉₊
def Δ := (1/2:ℝ)^a.bits

theorem req : 0 < a.required :=
  lt_of_lt_of_le (div_pos (mul_pos (by norm_num) a.dp) a.pos) (le_max_right _ _)

theorem sufficient_bits : a.Safe (a.d*a.Δ) := by
  have b := (Real.logb_le_iff_le_rpow (by norm_num : (1:ℝ)<2) a.req).mp (Nat.le_ceil _)
  rw [Real.rpow_natCast] at b
  rw [Safe,Δ,div_pow,one_pow,← mul_div_assoc,← mul_div_assoc,mul_one]
  obtain ⟨l,r⟩ := max_le_iff.mp b
  have t := a.dp
  refine ⟨by positivity,(div_le_iff₀ (by positivity)).mpr ?_,(div_le_iff₀ (by positivity)).mpr ?_⟩
  · rw [mul_comm (a.h * _)]
    exact (div_le_iff₀ (mul_pos a.step.1 (a.gap_pos _))).mp l
  · rw [mul_comm a.δ];exact (div_le_iff₀ a.pos).mp r

theorem bits_bound : a.bits ≤ 4 + a.K + a.K + a.Λ := by
  have n : (a.K:ℝ) ≤ 2^a.K := by
    exact_mod_cast (Nat.lt_two_pow_self (n := a.K)).le
  have t : (1/2:ℝ) ≤ 1-a.h/(2*a.d) := by
    have hd := a.dp
    have h : a.h/(2*a.d) ≤ 1/2 := (div_le_iff₀ (by positivity)).mpr
      (by linarith [a.step.2,a.dim])
    linarith
  have f : 1 ≤ 2^a.K * (1-a.time a.K) := by
    rw [time,sub_sub_cancel,← mul_pow]
    exact one_le_pow₀ (by linarith)
  have b : a.d ≤ (2:ℝ)^a.K * a.h :=
    le_trans (by rw [a.exact_ticks];nlinarith [a.dim,a.logs.1] : a.d ≤ a.K*a.h)
      (mul_le_mul_of_nonneg_right n a.step.1.le)
  have u : 2*a.d/a.δ ≤ (2:ℝ)^a.Λ := by
    have hp := a.pos
    have hd := a.dp
    have h := (Real.logb_le_iff_le_rpow (by norm_num : (1:ℝ)<2)
      (by positivity : 0 < 2*a.d/a.δ)).mp (Nat.le_ceil _)
    rwa [Real.rpow_natCast] at h
  apply Nat.ceil_le.mpr
  rw [Real.logb_le_iff_le_rpow (by norm_num : (1:ℝ)<2) a.req,Real.rpow_natCast]
  apply max_le
  · refine le_trans ?_ (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
      (Nat.le_add_right (4+a.K+a.K) a.Λ))
    rw [div_le_iff₀ (mul_pos a.step.1 (a.gap_pos _)),pow_add,pow_add]
    have d := mul_le_mul b f zero_le_one (le_trans a.dp.le b)
    linarith
  · refine le_trans ?_ (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
      (show 3+a.Λ ≤ 4+a.K+a.K+a.Λ by omega))
    rw [pow_add,show 16*a.d/a.δ = 2^3*(2*a.d/a.δ) by ring]
    exact mul_le_mul_of_nonneg_left u (by norm_num)

end Plan
variable {J : Type} [Fintype J] [Nonempty J] (P : Input J)

theorem rounds_bound : rounds P ≤ 3 * Fintype.card J * (plan P).Λ + 1 := by
  apply Nat.add_le_add_right
  apply Nat.mul_le_mul_left
  apply Nat.ceil_mono
  apply Real.logb_le_logb_of_le (by norm_num) (one_div_pos.mpr (radius P).1)
  rw [ρ,one_div,inv_div]
  change (plan P).d / _ ≤ _
  exact div_le_div_of_nonneg_right (by linarith [(plan P).dim]) (plan P).pos.le

theorem budget_scale :
    (plan P).Λ = ⌈logb 2 (128*(Fintype.card J:ℝ)^2/P.ε^2)⌉₊ ∧
    (plan P).K = 32768*(Fintype.card J)^3*(plan P).Λ^3 := by
  refine ⟨?_,by simp [Plan.K,plan]⟩
  unfold Plan.Λ
  congr 2
  change 2*(Fintype.card J:ℝ)/(γ P * P.τ₀/8) = _
  have hd : 0 < (Fintype.card J:ℝ) := by exact_mod_cast Fintype.card_pos
  have e := P.pos
  unfold γ Input.τ₀
  field_simp
  ring

end FixedPoint.One.Paper
