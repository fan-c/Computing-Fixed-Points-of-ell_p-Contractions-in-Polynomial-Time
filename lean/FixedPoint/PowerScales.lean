import FixedPoint.HalfPower

noncomputable section
open Finset Real
namespace FixedPoint.RatGame

open Taylor
variable {r : ℝ}

/-- Double z until the upper half is reached. On the last scale use the
linear continuation below the threshold. -/
def fraction (r : ℝ) (m : ℕ) : ℕ → ℝ → ℝ
  | 0, z => z
  | k+1, z => if 1/2 ≤ z then P r (-1) (m+6) (1-z)
    else P r (-1) (m+6) (1/2) * fraction r m k (2*z)

theorem fraction_bounds (h : 0 < r) (g : r < 1) (m k : ℕ)
    {z : ℝ} (hz : z ∈ Set.Icc (0:ℝ) 1) :
    0 ≤ fraction r m k z ∧ fraction r m k z ≤ factor m ^ k * z^r ∧
      ((1/2:ℝ)^k ≤ z → z^r ≤ fraction r m k z) := by
  obtain ⟨l,u⟩ := hz
  induction k generalizing z with
  | zero =>
    rw [fraction,pow_zero,pow_zero,one_mul]
    refine ⟨l,?_,fun e => by rw [le_antisymm u e,Real.one_rpow]⟩
    rcases l.eq_or_lt with e|e
    · rw [← e,Real.zero_rpow h.ne']
    · exact (Real.rpow_one _).symm.le.trans (Real.rpow_le_rpow_of_exponent_ge e u g.le)
  | succ k ih =>
    rw [fraction]
    split
    · rename_i e
      have a := half h g m (x := 1-z) ⟨by linarith,by linarith⟩
      rw [sub_sub_cancel] at a
      have f : 1 ≤ factor m := le_add_of_nonneg_right (by positivity)
      exact ⟨(rpow_nonneg l _).trans a.1,a.2.trans
        (mul_le_mul_of_nonneg_right (le_self_pow₀ f (by omega)) (rpow_nonneg l _)),fun _ => a.1⟩
    · rename_i e
      have a := half h g m (x := 1/2) ⟨by norm_num,le_rfl⟩
      rw [show (1:ℝ)-1/2 = 1/2 by norm_num] at a
      have pos := (Real.rpow_nonneg (by norm_num : (0:ℝ) ≤ 1/2) r).trans a.1
      obtain ⟨b,c,d⟩ := ih (z := 2*z) (by positivity) (by linarith)
      have t : (1/2:ℝ)^r * (2*z)^r = z^r := by
        rw [← Real.mul_rpow (by norm_num) (by positivity),show (1/2:ℝ)*(2*z) = z by ring]
      refine ⟨mul_nonneg pos b,(mul_le_mul a.2 c b (pos.trans a.2)).trans_eq ?_,fun y => ?_⟩
      · rw [mul_mul_mul_comm,t,pow_succ']
      · rw [pow_succ] at y
        rw [← t];exact mul_le_mul a.1 (d (by linarith)) (by positivity) pos

theorem factor_limit (m : ℕ) : factor m ^ (m+1) ≤ 9/8 := by
  have h : (((m:ℝ)+1)*(1/2:ℝ)^(m+5)) ≤ 1/32 := by
    rw [div_pow,one_pow,← mul_div_assoc,div_le_iff₀ (by positivity),pow_add]
    have k : ((m:ℝ)+1) ≤ 2^m := by exact_mod_cast Nat.lt_two_pow_self (n := m)
    linarith
  have e : factor m ≤ rexp ((1/2:ℝ)^(m+5)) := by
    rw [factor,add_comm];exact Real.add_one_le_exp _
  have g : 0 ≤ factor m := by unfold factor;positivity
  apply (pow_le_pow_left₀ g e (m+1)).trans
  rw [← Real.exp_nat_mul,Nat.cast_succ,← Real.le_log_iff_exp_le (by norm_num : (0:ℝ)<9/8)]
  have a := Real.log_le_sub_one_of_pos (by norm_num : 0 < (9/8:ℝ)⁻¹)
  rw [Real.log_inv] at a
  linarith

end FixedPoint.RatGame
