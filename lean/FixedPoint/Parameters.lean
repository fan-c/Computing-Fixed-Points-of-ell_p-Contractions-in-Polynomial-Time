import FixedPoint.Approximation
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-! Parameter ceilings, the median distance condition, counting heavy intervals
by overlap, and the two budgets of Section 5. -/
noncomputable section
open Finset Real
namespace FixedPoint
namespace Params

def degree (ζ : ℝ) := ⌈logb 2 (1/ζ)⌉₊
def depth (B r ζ : ℝ) := ⌈logb 2 B + logb 2 (1/ζ) / r⌉₊
def factor (L r : ℝ) := ⌈(16*L^2)^(1/r : ℝ)⌉₊

theorem degree_ok {ζ : ℝ} (hz : 0 < ζ) : (1/2:ℝ)^degree ζ ≤ ζ := by
  have h := (Real.logb_le_iff_le_rpow (by norm_num : (1:ℝ)<2)
    (by positivity : 0 < 1/ζ)).mp (Nat.le_ceil _)
  rw [Real.rpow_natCast] at h
  rw [degree, div_pow, one_pow, div_le_iff₀ (by positivity)]
  rw [div_le_iff₀ hz] at h
  linarith

theorem depth_ok {B ζ r : ℝ} (hb : 0 < B) (hz : 0 < ζ) (hr : 0 < r) :
    (B * (1/2 : ℝ)^depth B r ζ)^r ≤ ζ := by
  have h := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
    (Nat.le_ceil (logb 2 B + logb 2 (1/ζ) / r))
  rw [Real.rpow_add (by norm_num : (0:ℝ)<2),
    Real.rpow_logb (by norm_num) (by norm_num) hb, div_eq_mul_inv (logb 2 (1/ζ)) r,
    Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2), Real.rpow_logb (by norm_num)
      (by norm_num) (by positivity : 0 < 1/ζ), Real.rpow_natCast] at h
  change B * (1/ζ)^r⁻¹ ≤ (2:ℝ)^depth B r ζ at h
  have ht := Real.rpow_le_rpow (by positivity) h hr.le
  rw [Real.mul_rpow hb.le (by positivity), Real.rpow_inv_rpow (by positivity) hr.ne',
    ← mul_div_assoc, mul_one, div_le_iff₀ hz] at ht
  rw [div_pow, one_pow, ← mul_div_assoc, mul_one,
      Real.div_rpow hb.le (by positivity), div_le_iff₀ (by positivity)]
  linarith

theorem factor_ok {L r : ℝ} (hl : 0 < L) (hr : 0 < r) :
    16*L^2 ≤ (factor L r : ℝ)^r := by
  have ht := Real.rpow_le_rpow (by positivity : 0 ≤ (16*L^2)^(1/r:ℝ))
    (Nat.le_ceil _) hr.le
  rw [one_div, Real.rpow_inv_rpow (by positivity) hr.ne'] at ht
  simpa [factor, one_div] using ht

theorem scale_error {B K d w r : ℝ} (hb : 0 < B) (hk : 0 < K) (hw : 0 ≤ w)
    (hr : 0 < r) (h : K*w ≤ d) :
    (B*w)^r ≤ 2*(B/K)^r*(d^r/2) := by
  have hd : 0 ≤ d := (mul_nonneg hk.le hw).trans h
  have le : B*w ≤ (B/K)*d := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hk]
    nlinarith [mul_le_mul_of_nonneg_left h hb.le]
  have ht := Real.rpow_le_rpow (by positivity) le hr.le
  rw [Real.mul_rpow (by positivity) hd] at ht
  linarith

/-- Every interval in a collection to be split has weight above 1/K. -/
theorem heavy_count {A C : Type} [Fintype A] [Fintype C] (w : Law A)
    (W : C → A → Prop) {B K : ℝ} (hk : 0 < K)
    (overlap : ∀ u, ∑ i, flag (W i u) ≤ B+1)
    (heavy : ∀ i, 1/K ≤ w.avg (fun u => flag (W i u))) :
    (Fintype.card C:ℝ) ≤ (B+1)*K := by
  have h := sum_le_sum (s := univ) fun i _ => heavy i
  rw [← Law.sum] at h
  have le := h.trans (w.le overlap)
  simp only [sum_const, card_univ, nsmul_eq_mul, ← mul_div_assoc, mul_one] at le
  exact (div_le_iff₀ hk).mp le

theorem coarse_size {B H K : ℝ} (hb : 1 ≤ B) (hh : 1 ≤ H) (hk : 3 ≤ K) :
    1 + H*((B+1)*K + 2*K+2) ≤ 5*H*B*K := by
  have h₁ : K ≤ B*K := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left h₁ (show 0 ≤ H by linarith),
    mul_le_mul_of_nonneg_left hk (show 0 ≤ H by linarith)]

theorem fine_size {B H K N : ℝ} (hb : 1 ≤ B) (hh : 1 ≤ H) (hk : 0 ≤ K) (hn : K ≤ N) :
    5*H*B*K + H*(B+1)*N ≤ 8*H*B*N := by
  have hp : 0 < H := by linarith
  have hB : 0 < B := by linarith
  nlinarith [mul_le_mul_of_nonneg_left hn (show 0 ≤ H*B by positivity),
    mul_le_mul_of_nonneg_left hb (show 0 ≤ H*N by have : 0 ≤ N := hk.trans hn; positivity),
    mul_nonneg hp.le (hk.trans hn)]

/-- The support of the conditional law can be bounded by 2d n_c + 1.
The parameters are written as reals to separate arithmetic from ceilings. -/
theorem fine_budget {d H B S K L N nc : ℝ}
    (hd : 1 ≤ d) (hh : 1 ≤ H) (hb : 1 ≤ B) (hs : 1 ≤ S) (hk : 1 ≤ K)
    (hl : L = 256*d^3*H*B*S) (hn : N = L*K)
    (hc : nc ≤ 15*d*H*B*K*S) : d*(2*d*nc+1)/N ≤ 1/8 := by
  have hd' : 0 < d := by linarith
  have hh' : 0 < H := by linarith
  have hb' : 0 < B := by linarith
  have hs' : 0 < S := by linarith
  have hk' : 0 < K := by linarith
  have big : 1 ≤ d^2*H*B*S*K := by
    have dd := one_le_pow₀ hd (n := 2)
    exact one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le dd hh) hb) hs) hk
  rw [hn, hl, div_le_iff₀ (by positivity)]
  linarith [mul_le_mul_of_nonneg_left big hd'.le,
    mul_le_mul_of_nonneg_left hc (sq_nonneg d)]

theorem error_budget {d H B S K L N T M r : ℝ}
    (hd : 1 ≤ d) (hh : 1 ≤ H) (hb : 1 ≤ B) (hs : 1 ≤ S)
    (ht : 0 < T) (hm : 0 < M)
    (hl : L = 256*d^3*H*B*S) (hk : K = B*M) (hn : N = L*K)
    (ht' : T ≤ 8*d*H*B*N) (hm' : 16*L^2 ≤ M^r) :
    2*(B/K)^r/K ≤ (1/(12*d*T))/8 := by
  have hd' : 0 < d := by linarith
  have hh' : 0 < H := by linarith
  have hb' : 0 < B := by linarith
  have hs' : 0 < S := by linarith
  have hk' : 0 < K := by rw [hk]; positivity
  have hl' : 0 < L := by rw [hl]; positivity
  have h₀ : 96*d^2*H*B ≤ L := by
    rw [hl]
    have hh₀ := one_le_mul_of_one_le_of_one_le hd hs
    linarith [mul_le_mul_of_nonneg_left hh₀ (show 0 ≤ d^2*H*B by positivity),
      show 0 < d^2*H*B by positivity]
  rw [hn] at ht'
  have h₁ : 12*d*T ≤ L^2*K := by
    linarith [mul_le_mul_of_nonneg_left h₀ (mul_nonneg hl'.le hk'.le),
      mul_le_mul_of_nonneg_left ht' hd'.le]
  have h₂ : B/K = 1/M := by rw [hk]; field_simp
  rw [h₂, Real.div_rpow zero_le_one hm.le, Real.one_rpow]
  have hp := Real.rpow_pos_of_pos hm r
  field_simp
  linarith [mul_le_mul_of_nonneg_right hm' hk'.le]

end Params
end FixedPoint
