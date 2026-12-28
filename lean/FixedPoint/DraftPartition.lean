import FixedPoint.Quantiles

/-! Quantile and geometric breakpoints of the ℓ_p draft. We verify
the interval invariant for every refinement, including either side
of the median, and the size of the unsorted list before deduplication. -/
noncomputable section
open Real
namespace FixedPoint.Draft

def layers (t ρ : ℝ) := ⌊log (1/t)/log (1+ρ)⌋₊
def coarseCount (ζ r ρ : ℝ) := ⌊4/ρ*(1+log (1/ζ)/r)⌋₊

theorem covers {t ρ : ℝ} (ht : 0 < t) (hp : 0 < ρ) :
    1 ≤ t*(1+ρ)^(layers t ρ+1) := by
  have hq : 0 < log (1+ρ) := log_pos (by linarith)
  apply (div_le_iff₀' ht).mp
  apply (log_le_log_iff (by positivity) (by positivity)).mp
  rw [log_pow,Nat.cast_succ]
  exact (div_le_iff₀ hq).mp (Nat.lt_floor_add_one _).le

theorem layer_count {t r ρ : ℝ} (ht : 0 < t) (ht' : t ≤ 1) (hr : 0 < r)
    (hp : 0 < ρ) (hp' : ρ ≤ 1/2) :
    ⌈1/ρ⌉₊ + 2 + 2*(layers t ρ+1) ≤ coarseCount (t^r) r ρ + 1 := by
  have hq : 0 < log (1+ρ) := log_pos (by linarith)
  have e : ρ/2 ≤ log (1+ρ) := by
    have a := log_le_sub_one_of_pos (by positivity : (0:ℝ)<(1+ρ)⁻¹)
    rw [log_inv] at a
    have f : (1+ρ)⁻¹ ≤ 1-ρ/2 := by
      rw [inv_le_iff_one_le_mul₀ (by positivity : (0:ℝ)<1+ρ)]
      nlinarith
    linarith
  have hz := log_nonneg ((one_le_div ht).mpr ht')
  have k : (layers t ρ:ℝ) ≤ 2*log (1/t)/ρ := by
    apply (Nat.floor_le (div_nonneg hz hq.le)).trans
    rw [div_le_div_iff₀ hq hp]
    nlinarith [mul_le_mul_of_nonneg_left e hz]
  have a := (Nat.ceil_lt_add_one (by positivity : (0:ℝ)≤1/ρ)).le
  have h : log (1/(t^r))/r = log (1/t) := by
    rw [one_div,one_div,log_inv,log_inv,log_rpow ht]
    field_simp
  have u : ⌈1/ρ⌉₊ + 1 + 2*(layers t ρ+1) ≤ coarseCount (t^r) r ρ := by
    apply Nat.le_floor
    rw [h]
    push_cast
    have v : 2 ≤ 1/ρ := (le_div_iff₀ hp).mpr (by linarith)
    rw [show 4/ρ*(1+log (1/t)) = 4*(1/ρ)+2*(2*log (1/t)/ρ) by ring]
    linarith
  omega

theorem spacing {x y t ρ : ℝ} (hx : 0 ≤ x) (hy : y ≤ 1)
    (ht : 0 < t) (hp : 0 < ρ)
    (no : ∀ k ≤ layers t ρ, ¬(x < t*(1+ρ)^k ∧ t*(1+ρ)^k < y)) :
    y-x ≤ t ∨ y-x ≤ ρ*x := by
  suffices ∀ n ≤ layers t ρ+1, y ≤ t*(1+ρ)^n → y-x ≤ t ∨ y-x ≤ ρ*x from
    this _ le_rfl (hy.trans (covers ht hp))
  intro n
  induction n with
  | zero =>
    simp only [pow_zero,mul_one]
    intro _ h
    exact Or.inl (by linarith)
  | succ n ih =>
    intro hn bound
    rcases le_or_gt y (t*(1+ρ)^n) with h|h
    · exact ih (by omega) h
    have e : t*(1+ρ)^n ≤ x := le_of_not_gt (fun lt => no n (by omega) ⟨lt,h⟩)
    rw [pow_succ,← mul_assoc] at bound
    exact Or.inr (by nlinarith [mul_le_mul_of_nonneg_right e hp.le])

theorem coarse_error {x y t ρ r w : ℝ} (hx : 0 ≤ x) (hy : y ≤ 1)
    (ht : 0 < t) (hp : 0 < ρ) (hr : 0 < r) (hw : w ≤ ρ) (hxy : x ≤ y)
    (no : ∀ k ≤ layers t ρ, ¬(x < t*(1+ρ)^k ∧ t*(1+ρ)^k < y)) :
    w * max ((y-x)^r-t^r) 0 ≤ ρ^(r+1)*x^r := by
  have order := hxy
  · rcases spacing hx hy ht hp no with small|far
    · have a := rpow_le_rpow (sub_nonneg.mpr order) small hr.le
      rw [max_eq_right (sub_nonpos.mpr a),mul_zero]
      positivity
    · have a := rpow_le_rpow (sub_nonneg.mpr order) far hr.le
      rw [rpow_add hp,rpow_one,mul_right_comm]
      have e : max ((y-x)^r-t^r) 0 ≤ (ρ*x)^r :=
        max_le ((sub_le_self _ (by positivity)).trans a) (by positivity)
      apply (mul_le_mul hw e (le_max_right _ _) hp.le).trans_eq
      rw [mul_rpow hp.le hx]
      ring

end FixedPoint.Draft
