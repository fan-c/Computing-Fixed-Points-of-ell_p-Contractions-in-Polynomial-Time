import RationalEAH.Solve

noncomputable section
namespace PolyOracle.Provider
open Finset
open Matrix Ellipsoid EAH Approx
variable {n : ℕ}
variable {P : Window n} {rows : List (Row n)}
variable {u : Proxy n} {t : ℕ}
open LP Bits

def InputRow (r : Row n) (w : ℕ) := Short w r.c ∧ ∀ i, Short w (r.g i)

theorem lp_small {w : ℕ} (h : DataSmall P w) (s : ∀ r ∈ rows, InputRow r w)
    (z : Indices n rows.length) :
    Short (2*w+2) (rhs P rows z) ∧ ∀ j, Short w (coeff rows z j) := by
  rcases z with i|i|i
  · have t := s _ (List.get_mem rows i)
    simp only [rhs,coeff,Rat.cast_sub,Rat.cast_mul,Rat.cast_ofNat]
    have k : Short 1 2 := shortInt int2 (by norm_num)
    exact ⟨(t.1.sub (k.mul h.fee)).up (by omega),t.2⟩
  · refine ⟨?_,fun j => ?_⟩
    · rw [rhs,Rat.cast_neg];exact (h.lo i).neg.up (by omega)
    · simp only [coeff,apply_ite Rat.cast,Rat.cast_one,Rat.cast_zero]
      split
      · exact one.up (Nat.zero_le _)
      exact zero.up (Nat.zero_le _)
  refine ⟨(h.hi i).up (by omega),fun j => ?_⟩
  simp only [coeff,apply_ite Rat.cast,Rat.cast_one,Rat.cast_neg,Rat.cast_zero]
  split
  · exact one.neg.up (Nat.zero_le _)
  exact zero.up (Nat.zero_le _)

theorem scale_small {w : ℕ} (h : Short w P.fee) : scale P ≤ 2^(2+n+w) := by
  rw [scale,pow_add,pow_add]
  exact Nat.mul_le_mul (Nat.mul_le_mul (by decide) (Nat.lt_two_pow_self (n:=n)).le) (den_short h)

theorem guard_small {w b : ℕ} (h : Short w P.fee) {g : Fin n → ℚ}
    (s : ∀ i, Short b (g i)) : guard P g ≤ 2^(2+n+w+(n+b)) := by
  rw [guard,pow_add]
  apply Nat.mul_le_mul (scale_small h)
  refine (sum_le_sum (g:=fun _ => 2^b) (fun i _ => den_short (s i))).trans ?_
  rw [sum_const,smul_eq_mul,card_univ,Fintype.card_fin,pow_add]
  exact Nat.mul_le_mul_right _ (Nat.lt_two_pow_self (n:=n)).le

theorem live_size {w : ℕ} (h : Short w P.fee) (a : Live P rows t u) :
    ∃ e, Tracks u e ∧
    (∀ i, |e.c i| ≤ 2^((3+n)*bound n w)) ∧ ∀ i j, |e.A i j| ≤ 2^((3+n)*bound n w) := by
  obtain ⟨e,k,s,_⟩ := a.shape
  have p : t+1 ≤ bound n w := a.room.trans_le (capped a.good (den_short h))
  have m : size n t ≤ 2^((3+n)*bound n w) := by
    rw [size,pow_mul,pow_add (2:ℝ) 3 n]
    refine (pow_le_pow_left₀ (by positivity) (mul_le_mul
      (show (8:ℝ) ≤ 2^3 by norm_num) (bitNat n) (by positivity) (by positivity)) _).trans ?_
    exact pow_le_pow_right₀ (by
      rw [← pow_add];exact one_le_pow₀ (by norm_num)) p
  exact ⟨e,k,fun i => (s.1 i).trans m,fun i j => (s.2 i j).trans m⟩

theorem precision_size {d : ℕ} (p : 0 < d) : precision d ≤ 4*d := by
  rw [precision,pow_add,mul_comm]
  exact Nat.mul_le_mul_left _ (Nat.log2_self_le p.ne')

theorem height_size {w : ℕ} {a : Wire} {x : ℝ} (k : Names a x)
    (h : |x| ≤ 2^w) : height a ≤ 2^(w+2) := by
  have u := k 1 (by decide)
  norm_num at u
  have q : |(a 1:ℝ)| ≤ 2^w+1 := by linarith [abs_sub_abs_le_abs_sub (a 1:ℝ) x]
  have m : ⌈|a 1|⌉₊ ≤ 2^w+1 := Nat.ceil_le.mpr (by exact_mod_cast q)
  rw [height,pow_add]
  have := Nat.two_pow_pos w
  omega

/-- A precision request travelling down a sequence of gates. Each
factor includes the local upward dyadic rounding. -/
theorem path_size {w z d : ℕ} (p : d ≤ 2^z) (fs : List ℕ) (h : ∀ b ∈ fs, b ≤ 2^w) :
    d * fs.prod ≤ 2^(z+w*fs.length) := by
  rw [pow_add];apply Nat.mul_le_mul p
  induction fs with
  | nil => simp
  | cons a l ih =>
    rw [List.length_cons,List.prod_cons,Nat.mul_succ,pow_add,Nat.mul_comm]
    exact Nat.mul_le_mul (ih fun x g => h x (.tail _ g)) (h _ List.mem_cons_self)

end PolyOracle.Provider
