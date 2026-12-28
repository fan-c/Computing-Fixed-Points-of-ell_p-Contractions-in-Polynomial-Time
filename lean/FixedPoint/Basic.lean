import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring

/-! Finite distributions for both games. The type of indices may include repeated moves. -/
noncomputable section
open Finset
namespace FixedPoint

structure Law (A : Type) [Fintype A] where
  w : A → ℝ
  pos : ∀ a, 0 ≤ w a
  total : ∑ a, w a = 1

namespace Law
variable {A B : Type} [Fintype A] [Fintype B] (μ : Law A)

def avg (f : A → ℝ) : ℝ := ∑ a, μ.w a * f a

theorem mono {f g : A → ℝ} (h : ∀ a, f a ≤ g a) : μ.avg f ≤ μ.avg g :=
  sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (h a) (μ.pos a)

@[simp] theorem const (c : ℝ) : μ.avg (fun _ => c) = c := by
  rw [avg, ← sum_mul, μ.total, one_mul]

theorem le {f : A → ℝ} {b : ℝ} (h : ∀ a, f a ≤ b) : μ.avg f ≤ b :=
  (μ.mono (g := fun _ => b) h).trans_eq (μ.const b)

theorem ge {f : A → ℝ} {b : ℝ} (h : ∀ a, b ≤ f a) : b ≤ μ.avg f :=
  (μ.const b).symm.le.trans (μ.mono h)

theorem add (f g : A → ℝ) : μ.avg (fun a => f a + g a) = μ.avg f + μ.avg g := by
  simp only [avg, mul_add, sum_add_distrib]

theorem sub (f g : A → ℝ) : μ.avg (fun a => f a - g a) = μ.avg f - μ.avg g := by
  simp only [avg, mul_sub, sum_sub_distrib]

theorem scale (c : ℝ) (f : A → ℝ) :
    μ.avg (fun a => c * f a) = c * μ.avg f := by
  simp only [avg, mul_sum]
  exact sum_congr rfl fun _ _ => by ring

theorem right (f : A → ℝ) (c : ℝ) :
    μ.avg (fun a => f a * c) = μ.avg f * c := by
  simp only [avg, sum_mul, mul_assoc]

theorem sum (f : A → B → ℝ) :
    μ.avg (fun a => ∑ b, f a b) = ∑ b, μ.avg (fun a => f a b) := by
  simp only [avg, mul_sum]
  rw [sum_comm]

theorem abs_le (f : A → ℝ) : |μ.avg f| ≤ μ.avg (fun a => |f a|) := by
  unfold avg
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun a _ => ?_)
  rw [abs_mul, abs_of_nonneg (μ.pos a)]

theorem exists_le (f : A → ℝ) : ∃ a, 0 < μ.w a ∧ f a ≤ μ.avg f := by
  by_contra! h
  obtain ⟨a, ha⟩ : ∃ a, 0 < μ.w a := by
    by_contra! H
    have := sum_nonpos (s := univ) fun a _ => H a
    rw [μ.total] at this
    norm_num at this
  have H : μ.avg (fun _ => μ.avg f) < μ.avg f := by
    unfold avg
    refine sum_lt_sum (fun b _ => ?_) ⟨a, mem_univ _, ?_⟩
    · rcases (μ.pos b).eq_or_lt with hb | hb
      · rw [← hb, zero_mul, zero_mul]
      · exact mul_le_mul_of_nonneg_left (h b hb).le hb.le
    · exact mul_lt_mul_of_pos_left (h a ha) ha
  rw [μ.const] at H
  exact (lt_irrefl _) H

end Law

/-- Coordinate duality field for r = p - 1. -/
def V (r t : ℝ) : ℝ := if 0 ≤ t then |t| ^ r else -|t| ^ r

@[simp] theorem abs_V (r t : ℝ) : |V r t| = |t| ^ r := by
  unfold V
  split <;> simp [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg t) r)]

end FixedPoint
