import RationalLP
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.Constructions

noncomputable section
open Finset Real
namespace PolyOracle.EAH
variable {I A : Type} [Fintype I] [Fintype A]

structure Box (I : Type) where
  lo : I → ℝ
  hi : I → ℝ

def Box.inside (P : Box I) (x : I → ℝ) := ∀ i, P.lo i ≤ x i ∧ x i ≤ P.hi i

structure Rows (I A : Type) where
  c : A → ℝ
  g : A → I → ℝ
  bounded : ∀ a i, |g a i| ≤ 2

def Rows.u (U : Rows I A) (a : A) (x : I → ℝ) := U.c a + ∑ i, U.g a i * x i

def near (ν : ℝ) (x y : I → ℝ) : Prop := ∀ i, |x i - y i| ≤ ν

omit [Fintype A] in
theorem lipschitz (U : Rows I A) (a : A) {x y : I → ℝ} {ν : ℝ} (h : near ν x y) :
    U.u a x - U.u a y ≤ 2 * Fintype.card I * ν := by
  simp only [Rows.u, add_sub_add_left_eq_sub, ← sum_sub_distrib, ← mul_sub]
  refine (sum_le_sum (g := fun _ => 2 * ν) (fun i _ => ?_)).trans_eq (by simp; ring)
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  exact mul_le_mul (U.bounded a i) (h i) (abs_nonneg _) (by norm_num)

def cutBudget (n : ℕ) (R ν : ℝ) := ⌈2 * (n:ℝ) * (n+1) * log (R/ν)⌉₊ + 1

theorem decay (n : ℕ) {R ν : ℝ} (hR : 0 < R) (hν : 0 < ν)
    (v : ℕ → ℝ) (v₀ : v 0 ≤ R^n)
    (shrink : ∀ t < cutBudget n R ν, v (t+1) ≤ v t * rexp (-1/(2*(n:ℝ)+2))) :
    v (cutBudget n R ν) < ν^n := by
  let N := cutBudget n R ν
  let a := -1 / (2*(n:ℝ)+2)
  have bound : ∀ t ≤ N, v t ≤ R^n * rexp ((t:ℝ)*a) := by
    intro t
    induction t with
    | zero => intro _; simpa using v₀
    | succ t ih =>
      intro ht
      rw [Nat.cast_succ, add_mul, one_mul, Real.exp_add, ← mul_assoc]
      exact (shrink t ht).trans
        (mul_le_mul_of_nonneg_right (ih (Nat.le_of_succ_le ht)) (Real.exp_pos _).le)
  have hN : 2 * (n:ℝ) * (n+1) * log (R/ν) < (N:ℝ) := by
    unfold N cutBudget
    rw [Nat.cast_add, Nat.cast_one]
    exact lt_of_le_of_lt (Nat.le_ceil _) (lt_add_one _)
  apply lt_of_le_of_lt (bound N le_rfl)
  rw [← Real.log_lt_log_iff (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_exp, Real.log_pow, Real.log_pow]
  rw [Real.log_div hR.ne' hν.ne'] at hN
  unfold a
  rw [← mul_div_assoc, ← lt_sub_iff_add_lt', div_lt_iff₀ (by positivity)]
  linarith

/-- The center projection tolerance from the draft. -/
def tolerance (n : ℕ) (ζ : ℝ) := ζ / (4*(n:ℝ))

theorem gap_exact {n : ℕ} (hn : 0 < n) (ζ : ℝ) :
    2*(n:ℝ)*tolerance n ζ = ζ/2 := by
  unfold tolerance
  have : 0 < (n:ℝ) := by exact_mod_cast hn
  field_simp
  ring

def radius (n : ℕ) := 3 * Real.sqrt n
def calls (n : ℕ) (ζ : ℝ) := cutBudget n (radius n) (tolerance n ζ)

theorem radius_exact (n : ℕ) : (radius n)^2 = 9*(n:ℝ) := by
  rw [radius,mul_pow,Real.sq_sqrt (Nat.cast_nonneg _)]
  norm_num

theorem ratio (n : ℕ) (ζ : ℝ) :
    radius n / tolerance n ζ = 12 * (n:ℝ)*Real.sqrt n / ζ := by
  rw [radius,tolerance,div_div_eq_mul_div];ring

end PolyOracle.EAH
