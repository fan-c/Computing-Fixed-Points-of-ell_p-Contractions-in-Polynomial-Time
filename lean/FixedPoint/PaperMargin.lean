import FixedPoint.PaperLP

noncomputable section
open Finset Real
namespace FixedPoint.One.Paper

namespace Plan
variable (a : Plan)

theorem gap_pos (k : ℕ) : 0 < 1-a.time k := by
  have d := a.dp
  have e : a.h/(2*a.d) < 1 := (div_lt_one (by positivity)).mpr (by linarith [a.dim,a.step.2])
  rw [time,sub_sub_cancel]
  exact pow_pos (sub_pos.mpr e) _

theorem monotone : Monotone a.time := monotone_nat_of_le_succ fun n => (a.advance n).2.1

def Safe (e : ℝ) := 0 ≤ e ∧ 16*e ≤ a.h*(1-a.time a.K) ∧ 16*e ≤ a.δ

theorem sufficient {n : ℕ} (hn : n < a.K) {e : ℝ} (he : a.Safe e) :
    a.d*(a.time (n+1)-a.time n) + 2*a.time (n+1)*e ≤ a.h*(1-a.time (n+1)) := by
  have d := a.dp
  have link : 1-a.time (n+1) = (1-a.time n)*(1-a.h/(2*a.d)) := by
    rw [time,time,sub_sub_cancel,sub_sub_cancel,pow_succ]
  have l : a.h/(2*a.d) ≤ 1/4 := (div_le_iff₀ (by positivity)).mpr
    (by linarith [a.dim,a.step.2])
  have i : a.d*(a.time (n+1)-a.time n) = a.h*(1-a.time n)/2 := by
    rw [time,time,pow_succ,sub_sub_cancel]
    field_simp
    ring
  have j : 3/4*(1-a.time n) ≤ 1-a.time (n+1) := by
    rw [link,mul_comm]
    exact mul_le_mul_of_nonneg_left (by linarith) (a.gap_pos n).le
  have v := (he.2.1.trans (mul_le_mul_of_nonneg_left
    (sub_le_sub_left (a.monotone hn.le) 1) a.step.1.le))
  linarith [i,mul_le_mul_of_nonneg_left j a.step.1.le,
    mul_le_mul_of_nonneg_right (a.advance n).2.2.1 he.1,he.1]

end Plan

end FixedPoint.One.Paper
