import Machine.BitBasic

/-! Canonical signed binary rational words. The nonnegative integers
use one bit for zero. One sign and two delimiters are included. -/
noncomputable section
namespace FixedPoint.Bits

def digits (m : ℕ) := Nat.log 2 m + 1
def word (q : ℚ) := digits q.num.natAbs + digits q.den + 3

theorem binary {m n : ℕ} (h : m ≤ 2^n) : digits m ≤ n+1 := by
  by_cases u : m = 0
  · subst m;simp [digits]
  have p := (Nat.log_lt_iff_lt_pow (by decide : 1 < 2) u).mpr
    (show m < 2^(n+1) by rw [pow_succ];have := Nat.two_pow_pos n;omega)
  unfold digits;omega

def encoded (n : ℕ) (x : ℝ) :=
  ∃ q : ℚ, (q:ℝ) = x ∧ q.num.natAbs ≤ 2^n ∧ q.den ≤ 2^n ∧ word q ≤ 2*n+5

theorem encode {x : ℝ} {n : ℕ} (a : Short n x) : encoded n x := by
  obtain ⟨D,⟨d,rfl⟩,p,⟨z,hz⟩,hd,h⟩ := a
  have dp : (0:ℤ) < d := by exact_mod_cast p
  let q := Rat.divInt z d
  have val : (q:ℝ) = x := by
    rw [show q = Rat.divInt z d from rfl,Rat.cast_divInt,div_eq_iff p.ne',mul_comm,hz]
  have v : q.num.natAbs ≤ 2^n := by
    by_cases t : z = 0
    · simp [q,t]
    have e : z.natAbs ≤ 2^n := by
      rw [hz] at h
      have c : |z| ≤ ((2^n:ℕ):ℤ) := by exact_mod_cast h
      rw [← Int.natCast_natAbs] at c;exact_mod_cast c
    exact (Nat.le_of_dvd (Int.natAbs_pos.mpr t)
      (Int.natAbs_dvd_natAbs.mpr (Rat.num_dvd _ dp.ne'))).trans e
  have u : q.den ≤ 2^n := by
    have e : d.natAbs ≤ 2^n := by
      have g : |(d:ℝ)| ≤ 2^n := by rw [abs_of_pos p];exact hd
      have u : |d| ≤ ((2^n:ℕ):ℤ) := by exact_mod_cast g
      rw [← Int.natCast_natAbs] at u;exact_mod_cast u
    have c := Int.natAbs_dvd_natAbs.mpr (Rat.den_dvd z d)
    rw [Int.natAbs_natCast] at c
    exact (Nat.le_of_dvd (Int.natAbs_pos.mpr dp.ne') c).trans e
  exact ⟨q,val,v,u,by unfold word;have := binary v;have := binary u;omega⟩

theorem Short.ofCode {q : ℚ} {s : ℕ} (h : word q ≤ s) : Short s q := by
  have z (x : ℕ) (b : digits x ≤ s) : x ≤ 2^s :=
    (Nat.lt_pow_succ_log_self (by decide : 1 < 2) x).le.trans (Nat.pow_le_pow_right (by decide) b)
  have v := z _ (show digits q.num.natAbs ≤ s by unfold word at h;omega)
  have d := z _ (show digits q.den ≤ s by unfold word at h;omega)
  have e : (q.den:ℝ)*(q:ℝ) = q.num := by
    rw [mul_comm,Rat.cast_def,div_mul_cancel₀]
    exact_mod_cast q.den_ne_zero
  refine ⟨q.den,intN _,by exact_mod_cast q.den_pos,?_,by exact_mod_cast d,?_⟩
  · unfold On;rw [e];exact ⟨_,rfl⟩
  · rw [e]
    have u : |q.num| ≤ ((2^s:ℕ):ℤ) := by rw [← Int.natCast_natAbs];exact_mod_cast v
    exact_mod_cast u

theorem address {a N : ℕ} (h : a < N) : digits a ≤ N+1 :=
  binary (h.le.trans Nat.lt_two_pow_self.le)

/-- Before reduction, a product of cross terms and their signed sum
or difference fit two operand widths plus a carry. This also covers
comparisons by cross multiplication. -/
theorem cross {u v r s : ℤ} {w : ℕ} (a : u.natAbs ≤ 2^w) (b : v.natAbs ≤ 2^w)
    (c : r.natAbs ≤ 2^w) (d : s.natAbs ≤ 2^w) :
    (u*v).natAbs ≤ 2^(2*w) ∧ (u*v+r*s).natAbs ≤ 2^(2*w+1) ∧
    (u*v-r*s).natAbs ≤ 2^(2*w+1) := by
  have f := Nat.mul_le_mul a b
  have g := Nat.mul_le_mul c d
  rw [two_mul,pow_succ,pow_add,Int.natAbs_mul]
  have m := Int.natAbs_add_le (u*v) (r*s)
  have h := Int.natAbs_add_le (u*v) (-(r*s))
  rw [← sub_eq_add_neg] at h
  simp only [Int.natAbs_neg,Int.natAbs_mul] at m h
  omega

end FixedPoint.Bits
