import FixedPoint.PowerScales

noncomputable section
open Finset Real
namespace FixedPoint.RatGame

open Taylor One.Paper

/-- Integer arguments use the exact integer power. Only the fractional part
uses the polynomial evaluated on successive dyadic scales. -/
def pw (r : ℝ) (m : ℕ) (z : ℝ) :=
  let s := ⌊r⌋₊
  if r = s then z^s else z^s * fraction (r-s) m m z

theorem envelope {r : ℝ} (hr : 0 < r) (m : ℕ) {z : ℝ}
    (hz : z ∈ Set.Icc (0:ℝ) 1) :
    0 ≤ pw r m z ∧ pw r m z ≤ 9/8*z^r ∧ ((1/2:ℝ)^m ≤ z → z^r ≤ pw r m z) := by
  let n := ⌊r⌋₊
  have p := hz.1
  unfold pw
  dsimp only
  split
  · rename_i e
    have u : z^r = z^n := by rw [e,Real.rpow_natCast]
    rw [u]
    have a : 0 ≤ z^n := by positivity
    exact ⟨a,by change z^n ≤ _;linarith,fun _ => le_rfl⟩
  · rename_i e
    have h := sub_pos.mpr (lt_of_le_of_ne (Nat.floor_le hr.le) (Ne.symm e))
    have g : r-n < 1 := by unfold n;linarith [Nat.lt_floor_add_one r]
    obtain ⟨a,b,c⟩ := fraction_bounds h g m m hz
    have q : z^r = z^n * z^(r-n:ℝ) := by
      rw [← Real.rpow_natCast,← Real.rpow_add_of_nonneg p (Nat.cast_nonneg _) h.le,
        add_sub_cancel]
    rw [q]
    have u : factor m ^ m ≤ 9/8 :=
      (pow_le_pow_right₀ (le_add_of_nonneg_right (by positivity) : 1 ≤ factor m)
        (Nat.le_succ _)).trans (factor_limit m)
    refine ⟨mul_nonneg (by positivity) a,?_,fun t => mul_le_mul_of_nonneg_left
      (c t) (by positivity)⟩
    rw [mul_left_comm (9/8:ℝ)]
    exact mul_le_mul_of_nonneg_left (b.trans
      (mul_le_mul_of_nonneg_right u (rpow_nonneg p _))) (by positivity)

theorem polynomial {r x : ℝ} (hr : r ∈ Q) (hx : x ∈ Q) (m : ℕ) :
    P r (-1) m x ∈ Q := by
  have a (n : ℕ) : b r (-1) n ∈ Q := by
    induction n with
    | zero => rw [b];exact Q.one_mem
    | succ n ih => rw [b];rational_data
  exact Q.sum_mem fun i _ => Q.mul_mem (a i) (Q.pow_mem hx _)

theorem pw_rational {r z : ℝ} (hr : r ∈ Q) (hz : z ∈ Q) (m : ℕ) : pw r m z ∈ Q := by
  have f {s : ℝ} (hs : s ∈ Q) (k : ℕ) : fraction s m k z ∈ Q := by
    induction k generalizing z with
    | zero => exact hz
    | succ k ih =>
      rw [fraction]
      split
      · exact polynomial hs (by rational_data) _
      · exact Q.mul_mem (polynomial hs (by rational_data) _) (ih (by rational_data))
  unfold pw
  dsimp only
  split
  · rational_data
  · exact Q.mul_mem (Q.pow_mem hz _) (f (by rational_data) _)

end FixedPoint.RatGame
