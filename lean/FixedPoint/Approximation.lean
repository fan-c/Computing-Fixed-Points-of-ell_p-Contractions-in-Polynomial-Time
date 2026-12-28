import FixedPoint.Taylor
import FixedPoint.Rewards

/-! The coefficient block, its signed lower bound on a whole cell, and the
pointwise and average errors. Only the first S pairs of coefficients are read. -/
noncomputable section
open Finset
namespace FixedPoint
open Taylor

structure Block where
  base : ℝ
  plus : ℕ → ℝ
  minus : ℕ → ℝ

def Block.eval (q : Block) (S : ℕ) (z : ℝ) :=
  q.base + ∑ k ∈ range S, (q.plus k * (1 + z^(k+1)) + q.minus k * (1 - z^(k+1)))

def Block.feasible (q : Block) : Prop :=
  |q.base| ≤ 1 ∧ (∀ k, |q.plus k| ≤ 1) ∧ ∀ k, |q.minus k| ≤ 1

def Block.forced (q : Block) (σ α : ℝ) : Prop :=
  α ≤ σ * q.base ∧ (∀ k, 0 ≤ σ * q.plus k) ∧ ∀ k, 0 ≤ σ * q.minus k

def zeroBlock : Block := ⟨0, fun _ => 0, fun _ => 0⟩

theorem Block.lower {q : Block} {σ α z : ℝ} (hu : |σ| = 1)
    (hf : q.forced σ α) (hz : |z| ≤ 1) (S : ℕ) : α ≤ |q.eval S z| := by
  have hx : α ≤ σ * q.eval S z := by
    rw [eval, mul_add, mul_sum]
    refine hf.1.trans (le_add_of_nonneg_right (sum_nonneg fun k _ => ?_))
    have ht : |z^(k+1)| ≤ 1 := by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) hz
    rw [mul_add, ← mul_assoc, ← mul_assoc]
    exact add_nonneg (mul_nonneg (hf.2.1 k) (by linarith [(abs_le.mp ht).1]))
      (mul_nonneg (hf.2.2 k) (by linarith [(abs_le.mp ht).2]))
  exact (hx.trans (le_abs_self _)).trans_eq (by rw [abs_mul, hu, one_mul])

def seriesBlock (a r δ : ℝ) (S : ℕ) : Block where
  base := a * (1 - ∑ k ∈ range S, |b r δ (k+1)|)
  plus k := a * max (b r δ (k+1)) 0
  minus k := a * max (-b r δ (k+1)) 0

theorem series_eval (a r δ z : ℝ) (S : ℕ) :
    (seriesBlock a r δ S).eval S z = a * P r δ S z := by
  have hx (t x : ℝ) :
      a * max t 0 * (1+x) + a * max (-t) 0 * (1-x) = a * (|t| + t*x) := by
    rcases le_total 0 t with h | h
    · rw [max_eq_left h, max_eq_right (by linarith : -t ≤ 0), abs_of_nonneg h]; ring
    · rw [max_eq_right h, max_eq_left (by linarith : 0 ≤ -t), abs_of_nonpos h]; ring
  simp only [Block.eval, seriesBlock, hx, ← mul_sum, sum_add_distrib]
  rw [P, sum_range_succ', show b r δ 0 = 1 by rfl, pow_zero]
  ring

theorem series_feasible {a r δ : ℝ} (ha : |a| ≤ 1) (hr : 0 < r)
    (hδ : (r+1) * |δ| ≤ 1/4) (S : ℕ) : (seriesBlock a r δ S).feasible := by
  have aux : ∀ x : ℝ, |x| ≤ 1 → |a * max x 0| ≤ 1 := by
    intro x hx
    rw [abs_mul, abs_of_nonneg (le_max_right x 0)]
    exact mul_le_one₀ ha (le_max_right _ _) (max_le (abs_le.mp hx).2 zero_le_one)
  have hb : ∀ k, |b r δ k| ≤ 1 := fun k =>
    (b_bound hr hδ k).trans (pow_le_one₀ (by norm_num) (by norm_num))
  refine ⟨?_, fun k => aux _ (hb _), fun k => aux _ (by rw [abs_neg]; exact hb _)⟩
  simp only [seriesBlock, abs_mul]
  apply mul_le_one₀ ha (abs_nonneg _)
  have hn := sum_nonneg (s := range S) (fun k _ => abs_nonneg (b r δ (k+1)))
  rw [abs_le]
  constructor <;> linarith [tail_mass hr hδ S]

theorem series_forced {a r δ σ α : ℝ} (hr : 0 < r) (hδ : (r+1)*|δ| ≤ 1/4)
    (hs : σ*a = |a|) (ha : α ≤ 2*|a|/3) (S : ℕ) :
    (seriesBlock a r δ S).forced σ α := by
  simp only [Block.forced, seriesBlock, ← mul_assoc, hs]
  refine ⟨?_, fun _ => mul_nonneg (abs_nonneg _) (le_max_right _ _),
    fun _ => mul_nonneg (abs_nonneg _) (le_max_right _ _)⟩
  linarith [mul_le_mul_of_nonneg_left (tail_mass hr hδ S) (abs_nonneg a)]

theorem V_mul_pos (r a : ℝ) {t : ℝ} (ht : 0 < t) :
    V r (a*t) = V r a * t^r := by
  unfold V
  rw [abs_mul, abs_of_pos ht, Real.mul_rpow (abs_nonneg _) ht.le]
  by_cases ha : 0 ≤ a
  · rw [if_pos (mul_nonneg ha ht.le), if_pos ha]
  · rw [if_neg (not_le.mpr (mul_neg_of_neg_of_pos (lt_of_not_ge ha) ht)), if_neg ha, neg_mul]

theorem V_unit {r a : ℝ} (hr : 0 < r) (ha : |a| ≤ 1) : |V r a| ≤ 1 := by
  rw [abs_V]
  simpa using Real.rpow_le_rpow (abs_nonneg _) ha hr.le

/-- Signed binomial approximation far from the center. -/
theorem far_error {r a δ z : ℝ} (hr : 0 < r) (hδ : (r+1)*|δ| ≤ 1/4)
    (hz : |z| ≤ 1) (ha : |a*(1+δ*z)| ≤ 1) (S : ℕ) :
    |V r (a*(1+δ*z)) - (seriesBlock (V r a) r δ S).eval S z| ≤ (1/2:ℝ)^S := by
  have hp := (base_lower hr hδ hz).1
  have ht := Real.rpow_pos_of_pos hp r
  have he : V r (a*(1+δ*z)) - (seriesBlock (V r a) r δ S).eval S z =
      V r (a*(1+δ*z)) * (1 - relative r δ S z) := by
    rw [series_eval, V_mul_pos _ _ hp, relative, Real.rpow_neg hp.le]
    field_simp
  rw [he, abs_mul, abs_sub_comm]
  exact (mul_le_of_le_one_left (abs_nonneg _) (V_unit hr ha)).trans (relative_error hr hδ S hz)

def Phi (B r c h u : ℝ) (S : ℕ) : Block :=
  if |u-c| ≤ B*h then zeroBlock else seriesBlock (V r (u-c)) r (-h/(u-c)) S

def window (B c h u : ℝ) (terminal : Prop) := ¬terminal ∧ |u-c| ≤ B*h

theorem slope_small {B r c h u : ℝ} (hr : 0 < r) (hB : 4*(r+1) ≤ B)
    (hh : 0 < h) (hfar : B*h < |u-c|) :
    (r+1) * |(-h)/(u-c)| ≤ 1/4 := by
  have hp : 0 < |u-c| := (mul_pos (by linarith : 0 < B) hh).trans hfar
  rw [abs_div, abs_neg, abs_of_pos hh, ← mul_div_assoc, div_le_iff₀ hp]
  nlinarith [mul_le_mul_of_nonneg_right hB hh.le]

theorem phi_feasible {B r c h u : ℝ} (hr : 0 < r) (hB : 4*(r+1) ≤ B)
    (hh : 0 < h) (hu : |u-c| ≤ 1) (S : ℕ) : (Phi B r c h u S).feasible := by
  unfold Phi
  split
  · simp [zeroBlock, Block.feasible]
  · next hf => exact series_feasible (V_unit hr hu) hr (slope_small hr hB hh (lt_of_not_ge hf)) S

theorem phi_forced {B r c h u σ d : ℝ} (hr : 0 < r) (hB : 4*(r+1) ≤ B)
    (hh : 0 < h) (hfar : B*h < |u-c|) (hd : 0 ≤ d) (hdu : d ≤ |u-c|)
    (hs : (σ = 1 ∧ c ≤ u) ∨ (σ = -1 ∧ u < c)) (S : ℕ) :
    (Phi B r c h u S).forced σ (d^r/2) := by
  rw [Phi, if_neg (not_le.mpr hfar)]
  apply series_forced hr (slope_small hr hB hh hfar)
  · rw [abs_V]
    rcases hs with ⟨rfl, h⟩ | ⟨rfl, h⟩
    · simp [V, sub_nonneg.mpr h]
    · simp [V, not_le.mpr (sub_neg.mpr h)]
  · rw [abs_V]
    linarith [Real.rpow_le_rpow hd hdu hr.le, Real.rpow_nonneg hd r]

/-- The terminal convention applies even if u lies in the interval. -/
theorem local_error {B r c h u z ζ : ℝ} {terminal : Prop} {S : ℕ}
    (hr : 0 < r) (hB : 4*(r+1) ≤ B) (hh : 0 < h) (hz : |z| ≤ 1)
    (hu : |u - (c+h*z)| ≤ 1) (hS : (1/2:ℝ)^S ≤ ζ)
    (hH : terminal → (B*(2*h))^r ≤ ζ) :
    |V r (u-(c+h*z)) - (Phi B r c h u S).eval S z| ≤
      ζ + (B*(2*h))^r * flag (window B c h u terminal) := by
  have hb : 1 ≤ B := by linarith
  have hζ : 0 ≤ ζ := le_trans (by positivity) hS
  have hw : 0 ≤ (B*(2*h))^r := Real.rpow_nonneg (mul_nonneg (by linarith) (by positivity)) _
  unfold Phi
  split
  · next hn =>
    have he : |u-(c+h*z)| ≤ B*(2*h) := by
      have ht : |h*z| ≤ h := by rw [abs_mul, abs_of_pos hh]; exact mul_le_of_le_one_right hh.le hz
      rw [abs_le] at hn ht ⊢
      constructor <;> nlinarith
    simp only [zeroBlock, Block.eval, zero_mul, add_zero, sum_const_zero, sub_zero, abs_V]
    apply (Real.rpow_le_rpow (abs_nonneg _) he hr.le).trans
    by_cases hl : terminal
    · exact (hH hl).trans (le_add_of_nonneg_right (mul_nonneg hw (flag_nonneg _)))
    · rw [flag_yes (show window B c h u terminal from ⟨hl,hn⟩), mul_one]
      exact le_add_of_nonneg_left hζ
  · next hn =>
    have hδ := slope_small hr hB hh (lt_of_not_ge hn)
    have hu' : u - c ≠ 0 := abs_pos.mp ((mul_pos (by linarith : 0 < B) hh).trans (lt_of_not_ge hn))
    have hEq : u-(c+h*z) = (u-c)*(1+(-h/(u-c))*z) := by field_simp; ring
    rw [hEq] at hu ⊢
    exact (far_error hr hδ hz hu S).trans
      (hS.trans (le_add_of_nonneg_right (mul_nonneg hw (flag_nonneg _))))

end FixedPoint
