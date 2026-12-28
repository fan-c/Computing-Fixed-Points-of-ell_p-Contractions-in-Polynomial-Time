import Mathlib.Analysis.MeanInequalities

/-! Common denominators use integer-valued reals for exact identities.
A width n means numerator magnitude and positive denominator at most 2^n.
The extra sign bit and delimiters are charged separately. -/
noncomputable section
open Finset
namespace PolyOracle.Bits

def Whole (x : ℝ) := ∃ z : ℤ, x = z
def On (D x : ℝ) := Whole (D*x)
def Short (n : ℕ) (x : ℝ) :=
  ∃ D, Whole D ∧ 0 < D ∧ On D x ∧ D ≤ 2^n ∧ |D*x| ≤ 2^n

variable {x y D E : ℝ} {n m : ℕ}

theorem intN (i : ℕ) : Whole i := ⟨i,by simp⟩
theorem int0 : Whole 0 := ⟨0,by simp⟩
theorem int1 : Whole 1 := ⟨1,by simp⟩
theorem int2 : Whole 2 := ⟨2,by simp⟩
theorem Whole.add (a : Whole x) (b : Whole y) : Whole (x+y) := by
  obtain ⟨i,rfl⟩ := a
  obtain ⟨j,rfl⟩ := b
  exact ⟨i+j,by simp⟩
theorem Whole.sub (a : Whole x) (b : Whole y) : Whole (x-y) := by
  obtain ⟨i,rfl⟩ := a
  obtain ⟨j,rfl⟩ := b
  exact ⟨i-j,by simp⟩
theorem Whole.mul (a : Whole x) (b : Whole y) : Whole (x*y) := by
  obtain ⟨i,rfl⟩ := a
  obtain ⟨j,rfl⟩ := b
  exact ⟨i*j,by simp⟩
theorem Whole.pow (a : Whole x) (k : ℕ) : Whole (x^k) := by
  obtain ⟨i,rfl⟩ := a
  exact ⟨i^k,by simp⟩
theorem Whole.abs (a : Whole x) : Whole |x| := by
  obtain ⟨i,rfl⟩ := a
  exact ⟨|i|,by simp⟩
theorem Whole.sum {I : Type} (s : Finset I) (f : I → ℝ)
    (a : ∀ i ∈ s, Whole (f i)) : Whole (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using int0
  | insert i s h ih =>
    rw [sum_insert h]
    exact (a i (by simp)).add (ih fun j hj => a j (mem_insert_of_mem hj))
theorem Whole.prod {I : Type} (s : Finset I) (f : I → ℝ)
    (a : ∀ i ∈ s, Whole (f i)) : Whole (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using int1
  | insert i s h ih =>
    rw [prod_insert h]
    exact (a i (by simp)).mul (ih fun j hj => a j (mem_insert_of_mem hj))
theorem Whole.on (a : Whole x) (b : Whole D) : On D x := b.mul a

theorem On.add (a : On D x) (b : On D y) : On D (x+y) := by
  unfold On at *;rw [mul_add];exact a.add b
theorem On.sub (a : On D x) (b : On D y) : On D (x-y) := by
  unfold On at *;rw [mul_sub];exact a.sub b
theorem On.mul (a : On D x) (b : On E y) : On (D*E) (x*y) := by
  unfold On at *;rw [mul_mul_mul_comm];exact a.mul b
theorem On.factor (a : On D x) (b : Whole y) : On D (x*y) := by
  unfold On at *;rw [← mul_assoc];exact a.mul b
theorem On.extend (a : On D x) (b : Whole E) : On (D*E) x := by
  unfold On at *;rw [mul_right_comm];exact a.mul b
theorem On.each {I : Type} (s : Finset I) (f : I → ℝ)
    (a : ∀ i ∈ s, On D (f i)) : On D (∑ i ∈ s, f i) := by
  unfold On at *;rw [mul_sum];exact Whole.sum s _ a
theorem On.total {I : Type} [DecidableEq I] {s : Finset I} {i : I} (f : I → ℝ)
    (hf : ∀ j, Whole (f j)) (hi : i ∈ s) (a : On (D*f i) x) : On (D*∏ j ∈ s, f j) x := by
  rw [← mul_prod_erase s f hi,← mul_assoc]
  exact a.extend (Whole.prod _ _ fun j _ => hf j)
theorem On.short (a : On D x) (b : Whole D) (p : 0 < D) (h : D ≤ 2^n)
    (u : x ∈ Set.Icc (0:ℝ) 1) : Short n x :=
  ⟨D,b,p,a,h,by rw [abs_of_nonneg (mul_nonneg p.le u.1)]
                exact (mul_le_of_le_one_right p.le u.2).trans h⟩

theorem grow {a b : ℕ} (h : a ≤ b) : (2:ℝ)^a ≤ 2^b :=
  pow_le_pow_right₀ (by norm_num) h

theorem Short.up (a : Short n x) (h : n ≤ m) : Short m x := by
  obtain ⟨D,d,p,q,r,s⟩ := a
  exact ⟨D,d,p,q,r.trans (grow h),s.trans (grow h)⟩
theorem bitNat (k : ℕ) : (k:ℝ) ≤ 2^k := by exact_mod_cast (Nat.lt_two_pow_self (n:=k)).le

theorem shortInt (a : Whole x) (b : |x| ≤ 2^n) : Short n x :=
  ⟨1,int1,zero_lt_one,a.on int1,one_le_pow₀ (by norm_num),by simpa using b⟩


theorem zero : Short 0 0 := shortInt int0 (by norm_num)
theorem one : Short 0 1 := shortInt int1 (by norm_num)

theorem small {i : ℕ} (hi : i ≤ 2^n) : Short n i := by
  refine shortInt (intN i) ?_
  rw [abs_of_nonneg (Nat.cast_nonneg _)]
  exact_mod_cast hi

theorem Short.neg (a : Short n x) : Short n (-x) := by
  obtain ⟨D,d,p,q,r,s⟩ := a
  exact ⟨D,d,p,by simpa using (int0.on d).sub q,r,by simpa using s⟩

theorem Short.add (a : Short n x) (b : Short m y) : Short (n+m+1) (x+y) := by
  obtain ⟨D,d,p,q,r,s⟩ := a
  obtain ⟨E,e,i,j,k,l⟩ := b
  have v := j.extend d
  rw [mul_comm E D] at v
  refine ⟨D*E,d.mul e,mul_pos p i,(q.extend e).add v,?_,?_⟩
  · apply le_trans _ (grow (Nat.le_succ _))
    rw [pow_add];exact mul_le_mul r k i.le (by positivity)
  · rw [mul_add,pow_succ,pow_add,mul_two]
    apply (abs_add_le _ _).trans
    rw [mul_right_comm D E x,mul_assoc D E y,abs_mul (D*x),abs_mul D (E*y),abs_of_pos i,abs_of_pos p]
    exact add_le_add (mul_le_mul s k i.le (by positivity))
      (mul_le_mul r l (abs_nonneg _) (by positivity))

theorem Short.sub (a : Short n x) (b : Short m y) : Short (n+m+1) (x-y) := by
  rw [sub_eq_add_neg];exact a.add b.neg

theorem Short.mul (a : Short n x) (b : Short m y) : Short (n+m) (x*y) := by
  obtain ⟨D,d,p,q,r,s⟩ := a
  obtain ⟨E,e,i,j,k,l⟩ := b
  refine ⟨D*E,d.mul e,mul_pos p i,q.mul j,?_,?_⟩
  · rw [pow_add];exact mul_le_mul r k i.le (by positivity)
  · rw [mul_mul_mul_comm,abs_mul,pow_add];exact mul_le_mul s l (abs_nonneg _) (by positivity)

theorem Short.inv (a : Short n x) : Short n x⁻¹ := by
  by_cases h : x = 0
  · rw [h,inv_zero];exact zero.up (Nat.zero_le _)
  obtain ⟨D,d,p,q,r,s⟩ := a
  have u : Whole |D*x| := Whole.abs q
  refine ⟨|D*x|,u,abs_pos.mpr (mul_ne_zero p.ne' h),?_,s,?_⟩
  · unfold On
    rcases le_total 0 (D*x) with hx|hx
    · rw [abs_of_nonneg hx,mul_inv_cancel_right₀ h];exact d
    · rw [abs_of_nonpos hx,neg_mul,mul_inv_cancel_right₀ h];simpa using int0.sub d
  · rw [abs_mul,abs_abs,← abs_mul,mul_inv_cancel_right₀ h,abs_of_pos p];exact r

theorem Short.div (a : Short n x) (b : Short m y) : Short (n+m) (x/y) := by
  rw [div_eq_mul_inv];exact a.mul b.inv

theorem Short.pow (a : Short n x) (k : ℕ) : Short (n*k) (x^k) := by
  induction k with
  | zero => rw [mul_zero,pow_zero];exact one
  | succ k ih => rw [pow_succ,mul_add,mul_one];exact ih.mul a

theorem Short.sum {I : Type} (s : Finset I) (f : I → ℝ)
    (a : ∀ i ∈ s, Short n (f i)) : Short (s.card*(n+1)) (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using zero
  | insert i s h ih =>
    rw [sum_insert h,card_insert_of_notMem h]
    exact ((a i (by simp)).add (ih fun j hj => a j (mem_insert_of_mem hj))).up
      (by rw [add_mul,one_mul];omega)

end PolyOracle.Bits
