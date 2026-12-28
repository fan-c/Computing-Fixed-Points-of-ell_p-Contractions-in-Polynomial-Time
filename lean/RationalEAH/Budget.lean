import RationalEAH.Steps

noncomputable section
namespace PolyOracle.Provider
open Finset
open Matrix Ellipsoid EAH Approx
variable {n : ℕ}
variable {P : Window n} {rows : List (Row n)}
variable {u : Proxy n} {t : ℕ}

def bound (n w : ℕ) := 2*n*(n+1)*(4+n+n+w)+1
def fuel (P : Window n) := bound n (digits P.fee.den)

theorem capped (p : Good P) {w : ℕ} (short : P.fee.den ≤ 2^w) :
    P.N ≤ bound n w := by
  have a : (1:ℝ) ≤ n := by exact_mod_cast p.dim
  have x := p.fee.1
  have v : (P.fee:ℝ)⁻¹ ≤ P.fee.den := by
    have b : P.fee ≠ 0 := by exact_mod_cast x.ne'
    have t := min_fraction b
    rw [abs_of_pos x,div_le_iff₀ (by exact_mod_cast P.fee.den_pos : (0:ℝ) < P.fee.den)] at t
    rw [inv_le_iff_one_le_mul₀ x]
    linarith
  have z : Real.sqrt (n:ℝ) ≤ (n:ℝ) := Real.sqrt_le_iff.mpr ⟨by positivity,by nlinarith⟩
  have b : radius n / P.ν ≤ 2^(4+n+n+w) := by
    rw [Window.ν,ratio,div_eq_mul_inv,pow_add,pow_add,pow_add]
    exact mul_le_mul (mul_le_mul (mul_le_mul (by norm_num) (Bits.bitNat _) (by positivity)
      (by positivity)) (z.trans (Bits.bitNat _)) (by positivity) (by positivity))
      (v.trans (by exact_mod_cast short)) (by positivity) (by positivity)
  have h : Real.log (radius n / P.ν) ≤ (↑(4+n+n+w:ℕ):ℝ) := by
    refine (Real.log_le_log (div_pos (radius_ok p).1 p.gap) b).trans ?_
    rw [Real.log_pow]
    exact mul_le_of_le_one_right (by positivity) (by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)])
  unfold Window.N calls cutBudget bound
  apply Nat.succ_le_succ
  apply Nat.ceil_le.mpr
  push_cast
  push_cast at h
  exact mul_le_mul_of_nonneg_left h (by positivity)

theorem enough (p : Good P) : P.N ≤ fuel P :=
  capped p (Nat.lt_pow_succ_log_self (by decide : 1 < 2) _).le

theorem fuel_bound {w : ℕ} (short : Bits.Short w P.fee) : fuel P ≤ bound n (w+1) := by
  unfold fuel bound
  have a := binary (den_short short)
  gcongr

def seek (P : Window n) : ℕ → Proxy n → Proxy n × ℕ
  | 0, v => (v,0)
  | d+1, v =>
    match side P v with
    | none => (v,0)
    | some i =>
      let z := seek P d (next P v (axisCut P v i))
      (z.1,z.2+1)

theorem seek_ok {d : ℕ} (a : Live P rows t u) (h : P.N ≤ t+d) :
    let r := seek P d u
    Live P rows (t+r.2) r.1 ∧ side P r.1 = none := by
  induction d generalizing t u with
  | zero => exact (not_le.mpr a.room h).elim
  | succ d ih =>
    rw [seek]
    split
    next k => exact ⟨a,k⟩
    next i k =>
      obtain ⟨v,e⟩ := ih (a.face k) (by omega)
      dsimp only
      rw [show ∀ r : ℕ, t+(r+1)=t+1+r by omega]
      exact ⟨v,e⟩

end PolyOracle.Provider
