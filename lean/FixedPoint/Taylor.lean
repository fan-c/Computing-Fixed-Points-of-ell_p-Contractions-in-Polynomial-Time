import FixedPoint.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.MeanValue

/-! A finite proof of the binomial approximation. No infinite series identity is
assumed. The truncation satisfies a first-order ODE with one residual monomial. -/
noncomputable section
open Finset
namespace FixedPoint.Taylor

def b (r δ : ℝ) : ℕ → ℝ
  | 0 => 1
  | n+1 => (r-n) * δ * b r δ n / (n+1 : ℝ)

def P (r δ : ℝ) (S : ℕ) (t : ℝ) := ∑ k ∈ range (S+1), b r δ k * t^k

theorem P_succ (r δ : ℝ) (n : ℕ) :
    P r δ (n+1) = fun t => P r δ n t + b r δ (n+1) * t^(n+1) := by
  funext t; exact sum_range_succ _ _

theorem P_zero (r δ : ℝ) (n : ℕ) : P r δ n 0 = 1 := by
  induction n with
  | zero => simp [P, b]
  | succ n ih => simp [P_succ, ih]

variable {r δ : ℝ}

theorem ratio_bound (hr : 0 < r) (hδ : (r+1) * |δ| ≤ 1/4) (n : ℕ) :
    |(r-n) * δ| ≤ (n+1 : ℝ) / 4 := by
  rw [abs_mul]
  have hn : (0:ℝ) ≤ n := by positivity
  have hx : |r-(n:ℝ)| ≤ (n+1 : ℝ)*(r+1) := by
    rw [abs_le]; constructor <;> nlinarith
  refine (mul_le_mul_of_nonneg_right hx (abs_nonneg δ)).trans ?_
  rw [mul_assoc]
  nlinarith

theorem b_bound (hr : 0 < r) (hδ : (r+1) * |δ| ≤ 1/4) (n : ℕ) :
    |b r δ n| ≤ (1/4 : ℝ)^n := by
  induction n with
  | zero => simp [b]
  | succ n ih =>
    rw [b, abs_div, abs_of_pos (by positivity : (0:ℝ) < n+1), abs_mul,
        div_le_iff₀ (by positivity : (0:ℝ) < n+1)]
    refine (mul_le_mul (ratio_bound hr hδ n) ih (abs_nonneg _) (by positivity)).trans_eq ?_
    ring

theorem tail_mass (hr : 0 < r) (hδ : (r+1) * |δ| ≤ 1/4) (S : ℕ) :
    ∑ k ∈ range S, |b r δ (k+1)| ≤ 1/3 := by
  have aux : ∀ n : ℕ, (∑ k ∈ range n, |b r δ (k+1)|) + (1/4:ℝ)^n/3 ≤ 1/3 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ, pow_succ]
      have h := b_bound hr hδ (n+1)
      rw [pow_succ] at h
      linarith
  linarith [aux S, show 0 ≤ (1/4:ℝ)^S by positivity]

theorem ode (r δ : ℝ) (n : ℕ) (t : ℝ) :
    ∃ d, HasDerivAt (P r δ n) d t ∧
      (1+δ*t) * d - r*δ*P r δ n t = (n-r)*δ*b r δ n*t^n := by
  induction n with
  | zero =>
    have h : P r δ 0 = fun _ => 1 := by funext x; simp [P,b]
    rw [h]
    exact ⟨0, hasDerivAt_const _ _, by simp [b]⟩
  | succ n ih =>
    obtain ⟨d,hd,he⟩ := ih
    have ht : HasDerivAt (fun x : ℝ => x^(n+1))
        (((n:ℝ)+1)*t^n) t := by
      simpa using (hasDerivAt_id' t).pow (n+1)
    rw [P_succ]
    refine ⟨_, hd.add (ht.const_mul (b r δ (n+1))), ?_⟩
    have hb : ((n:ℝ)+1) * b r δ (n+1) = (r-n)*δ*b r δ n := by
      rw [b]; field_simp
    push_cast
    rw [pow_succ]
    linear_combination he + t^n * hb

theorem base_lower (hr : 0 < r) (hδ : (r+1) * |δ| ≤ 1/4)
    {t : ℝ} (ht : |t| ≤ 1) : 0 < 1+δ*t ∧ 3/4 ≤ (1+δ*t)^(r+1 : ℝ) := by
  have ha := abs_nonneg δ
  have hb : |δ*t| ≤ |δ| := by rw [abs_mul]; exact mul_le_of_le_one_right ha ht
  have hh := (abs_le.mp hb).1
  have h : 0 < 1+δ*t := by nlinarith
  refine ⟨h, le_trans ?_ (one_add_mul_self_le_rpow_one_add
    (show -1 ≤ δ*t by linarith) (show 1 ≤ r+1 by linarith))⟩
  nlinarith

def relative (r δ : ℝ) (n : ℕ) (t : ℝ) := P r δ n t * (1+δ*t)^(-r)
def residual (r δ : ℝ) (n : ℕ) (t : ℝ) := ((n:ℝ)-r)*δ*b r δ n*t^n / (1+δ*t)^(r+1 : ℝ)

theorem deriv_relative (n : ℕ) (t : ℝ) (ht : 0 < 1+δ*t) :
    HasDerivAt (relative r δ n) (residual r δ n t) t := by
  obtain ⟨d, hd, he⟩ := ode r δ n t
  have hbase : HasDerivAt (fun x => 1+δ*x) δ t := by
    simpa using ((hasDerivAt_id' t).const_mul δ).const_add 1
  have h := hd.mul (hbase.rpow_const (p := -r) (Or.inl ht.ne'))
  unfold relative residual
  rw [← he]
  convert h using 1
  rw [show -r - 1 = -(r + 1) by ring, Real.rpow_neg ht.le, Real.rpow_neg ht.le,
    Real.rpow_add_one ht.ne']
  have hp := Real.rpow_pos_of_pos ht r
  field_simp
  ring

theorem residual_bound (hr : 0 < r) (hδ : (r+1) * |δ| ≤ 1/4)
    (n : ℕ) (t : ℝ) (ht : |t| ≤ 1) : |residual r δ n t| ≤ (1/2 : ℝ)^n := by
  obtain ⟨hp,hb⟩ := base_lower hr hδ ht
  have hpow : (n:ℝ)+1 ≤ (2:ℝ)^n := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, Nat.cast_succ]; linarith [Nat.cast_nonneg (α := ℝ) n]
  unfold residual
  rw [abs_div, abs_of_pos (Real.rpow_pos_of_pos hp _), div_le_iff₀ (Real.rpow_pos_of_pos hp _),
    abs_mul, abs_mul, abs_pow, abs_mul, abs_sub_comm, ← abs_mul]
  have hb' := mul_le_mul (ratio_bound hr hδ n) (b_bound hr hδ n)
    (abs_nonneg _) (by positivity)
  apply le_trans (mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) (abs_nonneg _))
    (pow_le_one₀ (abs_nonneg _) ht))
  apply hb'.trans
  calc
    _ ≤ (2:ℝ)^n / 4 * (1/4 : ℝ)^n := by gcongr
    _ = (1/2 : ℝ)^n * (1/4) := by
      rw [show (1/2:ℝ) = 2 * (1/4) by norm_num, mul_pow]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)

theorem relative_error (hr : 0 < r) (hδ : (r+1) * |δ| ≤ 1/4)
    (S : ℕ) {z : ℝ} (hz : |z| ≤ 1) : |relative r δ S z - 1| ≤ (1/2:ℝ)^S := by
  have aux : ∀ x ∈ Set.Icc (-1:ℝ) 1,
      HasDerivWithinAt (relative r δ S) (residual r δ S x) (Set.Icc (-1) 1) x :=
    fun x hx => (deriv_relative S x (base_lower hr hδ (abs_le.mpr hx)).1).hasDerivWithinAt
  have hm := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le aux
    (fun x hx => by rw [Real.norm_eq_abs]; exact residual_bound hr hδ S x (abs_le.mpr hx))
    (convex_Icc _ _) (show (0:ℝ) ∈ Set.Icc (-1:ℝ) 1 by constructor <;> norm_num)
    (show z ∈ Set.Icc (-1:ℝ) 1 from abs_le.mp hz)
  have hzero : relative r δ S 0 = 1 := by simp [relative, P_zero]
  rw [hzero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at hm
  exact hm.trans (mul_le_of_le_one_right (by positivity) hz)

end FixedPoint.Taylor
