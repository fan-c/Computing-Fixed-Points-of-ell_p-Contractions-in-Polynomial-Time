import FixedPoint.DraftFeature
import Mathlib.Analysis.MeanInequalitiesPow

/-! Same-sign modulus, end-piece error and linear interpolation between
two adjacent nodes of the new local feature construction. -/
noncomputable section
open Real Finset
namespace FixedPoint.Draft

theorem modulus_ordered {x y r : ℝ} (hx : 0 ≤ x) (hy : y ≤ 1) (xy : x ≤ y)
    (hr : 0 < r) : y^r-x^r ≤ (r+1)*(y-x)^min 1 r := by
  have h := sub_nonneg.mpr xy
  rcases le_total r 1 with small|big
  · rw [min_eq_right small]
    have e := Real.rpow_add_le_add_rpow hx h hr.le small
    rw [add_sub_cancel] at e
    nlinarith [Real.rpow_nonneg h r]
  · rw [min_eq_left big,Real.rpow_one]
    rcases xy.eq_or_lt with eq|lt
    · rw [eq,sub_self,sub_self,mul_zero]
    obtain ⟨u,hu,slope⟩ := exists_hasDerivAt_eq_slope
      (fun z : ℝ => z^r) (fun z => r*z^(r-1)) lt
      (Real.continuous_rpow_const hr.le).continuousOn
      (fun _ _ => Real.hasDerivAt_rpow_const (.inr big))
    have le : u^(r-1) ≤ 1 := by
      simpa using Real.rpow_le_rpow (hx.trans hu.1.le) (hu.2.le.trans hy) (sub_nonneg.mpr big)
    have der : r*u^(r-1) ≤ r+1 := by nlinarith
    have eq : r*u^(r-1)*(y-x) = y^r-x^r := (eq_div_iff (sub_pos.mpr lt).ne').mp slope
    rw [← eq]
    exact mul_le_mul_of_nonneg_right der h

theorem modulus_nonneg {x y r : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1)
    (hy : y ∈ Set.Icc (0:ℝ) 1) (hr : 0 < r) :
    |x^r-y^r| ≤ (r+1)*|x-y|^min 1 r := by
  rcases le_total x y with xy|yx
  · rw [abs_sub_comm,abs_sub_comm x y,abs_of_nonneg (sub_nonneg.mpr xy),
      abs_of_nonneg (sub_nonneg.mpr (rpow_le_rpow hx.1 xy hr.le))]
    exact modulus_ordered hx.1 hy.2 xy hr
  · rw [abs_of_nonneg (sub_nonneg.mpr yx),
      abs_of_nonneg (sub_nonneg.mpr (rpow_le_rpow hy.1 yx hr.le))]
    exact modulus_ordered hy.1 hx.2 yx hr

theorem modulus {x y r : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) (hr : 0 < r)
    (side : 0 ≤ x ∧ 0 ≤ y ∨ x ≤ 0 ∧ y ≤ 0) :
    |V r x - V r y| ≤ (r+1)*|x-y|^min 1 r := by
  rcases side with a|a
  · rw [V,V,if_pos a.1,if_pos a.2,abs_of_nonneg a.1,abs_of_nonneg a.2]
    exact modulus_nonneg ⟨a.1,(abs_le.mp hx).2⟩ ⟨a.2,(abs_le.mp hy).2⟩ hr
  · have e (u : ℝ) (hu : u ≤ 0) : V r u = -|u|^r := by
      rcases hu.eq_or_lt with h|h
      · simp [h,V,Real.zero_rpow hr.ne']
      · rw [V,if_neg (not_le.mpr h)]
    rw [e x a.1,e y a.2,neg_sub_neg,abs_sub_comm]
    have h := modulus_nonneg ⟨abs_nonneg x,hx⟩ ⟨abs_nonneg y,hy⟩ hr
    rw [abs_of_nonpos a.1,abs_of_nonpos a.2,neg_sub_neg,abs_sub_comm y x] at h
    rwa [abs_of_nonpos a.1,abs_of_nonpos a.2]

theorem constant_block (t v r : ℝ) (n : ℕ) : read t n (partialSum v r 0) = v := by
  unfold partialSum
  rw [partial_sums,sum_range_succ']
  simp [Taylor.b]

theorem grid_error {x y r ζ h : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) (hr : 0 < r)
    (side : 0 ≤ x ∧ 0 ≤ y ∨ x ≤ 0 ∧ y ≤ 0)
    (close : |x-y| ≤ h) (step : (r+1)*h^min 1 r ≤ ζ/4) :
    |V r x - V r y| ≤ ζ/4 :=
  (modulus hx hy hr side).trans ((mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (abs_nonneg _) close (le_min zero_le_one hr.le))
    (by positivity : 0 ≤ r+1)).trans step)

theorem interpolated_error {t a b x y v ζ : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1)
    (ha : |a-x| ≤ ζ/4) (hb : |b-y| ≤ ζ/4)
    (hx : |x-v| ≤ ζ/4) (hy : |y-v| ≤ ζ/4) :
    |mix t a b-v| ≤ ζ/2 := by
  apply interpolate ht
  · linarith [abs_sub_le a x v]
  · linarith [abs_sub_le b y v]

theorem step_exact {ζ r : ℝ} (hz : 0 < ζ) (hr : 0 < r) :
    let τ := min 1 r
    let h := (ζ/(4*(r+1)))^(1/τ)
    (r+1)*h^τ = ζ/4 := by
  intro τ h
  have p : 0 < τ := lt_min zero_lt_one hr
  unfold h
  rw [← Real.rpow_mul (by positivity),one_div,inv_mul_cancel₀ p.ne',Real.rpow_one]
  field_simp

end FixedPoint.Draft
