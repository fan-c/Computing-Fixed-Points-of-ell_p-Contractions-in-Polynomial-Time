import FixedPoint.Basic

/-! Discount, residual check, and the Minty inequality for every real p > 1. -/
noncomputable section
open Finset
namespace FixedPoint
variable {J : Type} [Fintype J]

def dp (p : ℝ) (x y : J → ℝ) := (∑ j, |x j - y j| ^ p) ^ (1 / p : ℝ)
def InCube (x : J → ℝ) : Prop := ∀ j, x j ∈ Set.Icc (0 : ℝ) 1
def M₀ (γ ε p : ℝ) := γ * (ε / 8) ^ p / 16

theorem dp_nonneg (p : ℝ) (x y : J → ℝ) : 0 ≤ dp p x y := by
  unfold dp
  positivity

theorem dp_comm (p : ℝ) (x y : J → ℝ) : dp p x y = dp p y x := by
  unfold dp
  simp_rw [abs_sub_comm (x _) (y _)]

theorem dp_pow {p : ℝ} (hp : 0 < p) (x y : J → ℝ) :
    dp p x y ^ p = ∑ j, |x j - y j| ^ p := by
  rw [dp, one_div, Real.rpow_inv_rpow (by positivity) hp.ne']

theorem dp_tri {p : ℝ} (hp : 1 ≤ p) (x y z : J → ℝ) :
    dp p x z ≤ dp p x y + dp p y z := by
  simpa [dp, sub_add_sub_cancel] using
    Real.Lp_add_le univ (fun j => x j - y j) (fun j => y j - z j) hp

theorem dp_bound [Nonempty J] {p a : ℝ} (hp : 1 ≤ p) (ha : 0 ≤ a)
    {x y : J → ℝ} (h : ∀ j, |x j - y j| ≤ a) :
    dp p x y ≤ Fintype.card J * a := by
  have hp0 : 0 < p := by linarith
  have hd : 1 ≤ (Fintype.card J : ℝ) := by exact_mod_cast Fintype.card_pos (α := J)
  apply (Real.rpow_le_rpow_iff (dp_nonneg _ _ _) (by positivity) hp0).mp
  rw [dp_pow hp0, Real.mul_rpow (by positivity) ha]
  calc
    _ ≤ ∑ _j : J, a ^ p :=
      sum_le_sum fun j _ => Real.rpow_le_rpow (abs_nonneg _) (h j) hp0.le
    _ = (Fintype.card J : ℝ) * a ^ p := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (by simpa using Real.rpow_le_rpow_of_exponent_le hd hp) (by positivity)

theorem dp_scale {p a : ℝ} (hp : 0 < p) (ha : 0 ≤ a) (x y : J → ℝ) :
    dp p (fun j => a * x j) (fun j => a * y j) = a * dp p x y := by
  simp only [dp, ← mul_sub, abs_mul, abs_of_nonneg ha, Real.mul_rpow ha (abs_nonneg _),
    ← mul_sum, Real.mul_rpow (Real.rpow_nonneg ha p)
      (sum_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) _),
    one_div, Real.rpow_rpow_inv ha hp.ne']

theorem discount_accept [Nonempty J] {p γ ε : ℝ} (hp : 1 < p)
    (hγ : 0 ≤ γ) (hscale : (Fintype.card J : ℝ) * γ ≤ ε / 8)
    {x f : J → ℝ} (hf : InCube f)
    (ha : dp p (fun j => (1 - γ) * f j) x ≤ ε / 2) : dp p f x ≤ 5 * ε / 8 := by
  have h : dp p f (fun j => (1 - γ) * f j) ≤ Fintype.card J * γ := by
    apply dp_bound hp.le hγ
    intro j
    rw [show f j - (1-γ) * f j = γ * f j by ring,
      abs_of_nonneg (mul_nonneg hγ (hf j).1)]
    exact mul_le_of_le_one_right hγ (hf j).2
  linarith [dp_tri hp.le f (fun j => (1 - γ) * f j) x]

theorem mul_V {p : ℝ} (hp : 1 < p) (t : ℝ) : t * V (p-1) t = |t| ^ p := by
  have h : |t| ^ p = |t| * |t| ^ (p-1) := by
    have := Real.rpow_add_of_nonneg (abs_nonneg t) (by norm_num : (0:ℝ) ≤ 1)
      (sub_nonneg.mpr hp.le)
    rwa [add_sub_cancel, Real.rpow_one] at this
  rw [h, V]
  split
  · next ht => simp [abs_of_nonneg ht]
  · next ht => rw [abs_of_neg (lt_of_not_ge ht)]; ring

theorem field_holder {p : ℝ} (hp : 1 < p) (x y f : J → ℝ) :
    ∑ j, (y j - f j) * V (p-1) (y j - x j) ≤ dp p y f * dp p y x ^ (p-1) := by
  have hpq := Real.HolderConjugate.conjExponent hp
  have he : 1 / p.conjExponent = 1 / p * (p-1) := by
    rw [one_div, one_div, mul_sub, inv_mul_cancel₀ (by linarith : p ≠ 0), mul_one]
    linarith [hpq.inv_add_inv_eq_one]
  refine (Real.inner_le_Lp_mul_Lq univ (fun j => y j - f j)
    (fun j => V (p-1) (y j - x j)) hpq).trans_eq ?_
  simp only [abs_V, ← Real.rpow_mul (abs_nonneg _), hpq.sub_one_mul_conj, dp, he]
  rw [Real.rpow_mul (show 0 ≤ ∑ j, |y j - x j| ^ p by positivity)]

/-- A single rejected query. Here f is F(x), s is the fixed point of the discounted map.
The only contraction instance used is between x and s. -/
theorem minty [Nonempty J] {p γ ε ρ : ℝ} (hp : 1 < p) (hγ : 0 < γ) (hγ1 : γ ≤ 1)
    (hε : 0 < ε) (hρ : 0 ≤ ρ) (hr : (Fintype.card J : ℝ) * ρ ≤ γ * ε / 1024)
    {x f s y : J → ℝ} (hcontr : dp p f s ≤ (1-γ) * dp p x s)
    (hreject : ε / 2 < dp p f x) (hy : ∀ j, |y j - s j| ≤ ρ) :
    8 * M₀ γ ε p ≤ ∑ j, (f j - x j) * V (p-1) (y j - x j) := by
  have hys := (dp_bound hp.le hρ hy).trans hr
  have hxs : ε / 4 < dp p x s := by
    have ht := dp_tri hp.le f s x
    rw [dp_comm p s x] at ht
    nlinarith [mul_nonneg hγ.le (dp_nonneg p x s)]
  have hA : ε / 8 < dp p y x := by
    have ht := dp_tri hp.le x y s
    rw [dp_comm p x y] at ht
    nlinarith [mul_le_of_le_one_left hε.le hγ1]
  have hyf : dp p y f ≤ (1 - γ/2) * dp p y x := by
    have ht := dp_tri hp.le y s f
    rw [dp_comm p s f] at ht
    have ht' := dp_tri hp.le x y s
    rw [dp_comm p x y] at ht'
    nlinarith [mul_le_mul_of_nonneg_left ht' (sub_nonneg.mpr hγ1),
      mul_nonneg hγ.le (dp_nonneg p y s), mul_lt_mul_of_pos_left hA hγ]
  have hdot : (∑ j, (f j - x j) * V (p-1) (y j - x j)) =
      dp p y x ^ p - ∑ j, (y j - f j) * V (p-1) (y j - x j) := by
    rw [dp_pow (by linarith : 0 < p), ← sum_sub_distrib]
    apply sum_congr rfl
    intro j _
    rw [← mul_V hp]
    ring
  have hpow : dp p y x ^ p = dp p y x * dp p y x ^ (p-1) := by
    have := Real.rpow_add_of_nonneg (dp_nonneg p y x) (by norm_num : (0:ℝ) ≤ 1)
      (sub_nonneg.mpr hp.le)
    rwa [add_sub_cancel, Real.rpow_one] at this
  have hm := mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (by positivity) hA.le (show 0 ≤ p by linarith)) hγ.le
  rw [hdot, M₀]
  have hb := (field_holder hp x y f).trans
    (mul_le_mul_of_nonneg_right hyf (Real.rpow_nonneg (dp_nonneg p y x) (p-1)))
  rw [hpow] at hm ⊢
  linarith
end FixedPoint
