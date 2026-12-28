import FixedPoint.Taylor
import FixedPoint.PaperData

noncomputable section
open Finset Real
namespace FixedPoint.RatGame

open Taylor
variable {r : ℝ}

/-- The residual coefficient of the binomial truncation on [0,1/2].
The factor n cancels against the 1/n from the coefficient bound. -/
theorem negative_tail (h : 0 < r) (g : r < 1) (n : ℕ) :
    b r (-1) (n+1) ≤ 0 ∧ ((n:ℝ)+1)*(-b r (-1) (n+1)) ≤ 1 := by
  induction n with
  | zero => simp [b];constructor <;> linarith
  | succ n ih =>
    have t : 0 ≤ (n:ℝ)+1-r := by linarith [Nat.cast_nonneg (α := ℝ) n]
    rw [b,Nat.cast_succ,show (r-((n:ℝ)+1))* -1 = (n:ℝ)+1-r by ring]
    refine ⟨div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos t ih.1)
      (by positivity),?_⟩
    rw [mul_neg,mul_div_cancel₀ _ (by positivity)]
    nlinarith [mul_nonpos_of_nonneg_of_nonpos h.le ih.1]

theorem residual_half (h : 0 < r) (g : r < 1) (n : ℕ)
    {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) (1/2)) :
    0 ≤ residual r (-1) (n+1) x ∧ residual r (-1) (n+1) x ≤ 4*(1/2:ℝ)^(n+1) := by
  obtain ⟨l,u⟩ := hx
  have y : 1/2 ≤ 1 + -1*x := by linarith
  have d : 1/4 ≤ (1 + -1*x)^(r+1) := by
    have a := Real.rpow_le_rpow (by norm_num) y (by linarith : 0 ≤ r+1)
    have p := Real.rpow_le_rpow_of_exponent_ge (by norm_num : (0:ℝ) < 1/2)
      (by norm_num) (by linarith : r+1 ≤ (2:ℝ))
    rw [Real.rpow_two] at p
    linarith
  have z := negative_tail h g n
  have c : 0 ≤ ((n:ℝ)+1-r)* -1*b r (-1) (n+1) := by
    rw [mul_assoc,neg_one_mul]
    exact mul_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) n]) (neg_nonneg.mpr z.1)
  have k : ((n:ℝ)+1-r)* -1*b r (-1) (n+1) ≤ 1 := by
    nlinarith [z.2,mul_nonpos_of_nonneg_of_nonpos h.le z.1]
  unfold Taylor.residual
  rw [Nat.cast_succ]
  refine ⟨div_nonneg (mul_nonneg c (by positivity)) (by linarith),
    (div_le_iff₀ (by linarith)).mpr ?_⟩
  have ht : x^(n+1) ≤ (1/2:ℝ)^(n+1) := by gcongr
  linarith [mul_le_mul k ht (by positivity) zero_le_one,
    mul_le_mul_of_nonneg_left d (by positivity : 0 ≤ (1/2:ℝ)^(n+1))]

def factor (m : ℕ) := 1+(1/2:ℝ)^(m+5)

theorem half (h : 0 < r) (g : r < 1) (m : ℕ)
    {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) (1/2)) :
    (1-x)^r ≤ P r (-1) (m+6) x ∧ P r (-1) (m+6) x ≤ factor m * (1-x)^r := by
  let n := m+6
  have p : 0 < 1-x := by linarith [hx.2]
  have hzero : relative r (-1) n 0 = 1 := by simp [relative, P_zero]
  have d (u : ℝ) (hu : u ∈ Set.Icc (0:ℝ) x) :
      HasDerivAt (relative r (-1) n) (residual r (-1) n u) u :=
    deriv_relative n u (by linarith [hu.2])
  have hb : 1 ≤ relative r (-1) n x ∧ relative r (-1) n x ≤ factor m := by
    rcases hx.1.eq_or_lt with e|e
    · rw [← e,hzero];exact ⟨le_rfl,le_add_of_nonneg_right (by positivity)⟩
    obtain ⟨c,hc,ec⟩ := exists_hasDerivAt_eq_slope _ _ e
      (show ContinuousOn (relative r (-1) n) (Set.Icc 0 x) from
        fun u hu => (d u hu).continuousAt.continuousWithinAt)
      (fun u hu => d u (Set.Ioo_subset_Icc_self hu))
    rw [hzero,sub_zero,eq_div_iff e.ne'] at ec
    have a := residual_half h g (m+5) (x := c) ⟨hc.1.le,hc.2.le.trans hx.2⟩
    change 0 ≤ residual r (-1) n c ∧ residual r (-1) n c ≤ 4*(1/2:ℝ)^(m+6) at a
    rw [show m+6 = m+5+1 from rfl,pow_succ] at a
    unfold factor
    constructor <;> linarith [mul_nonneg a.1 e.le,mul_le_mul a.2 hx.2 e.le (by positivity)]
  unfold relative at hb
  rw [neg_one_mul,← sub_eq_add_neg,Real.rpow_neg p.le,← div_eq_mul_inv,
    le_div_iff₀ (Real.rpow_pos_of_pos p _),div_le_iff₀ (Real.rpow_pos_of_pos p _),one_mul] at hb
  exact hb

end FixedPoint.RatGame
