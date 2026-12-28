import Machine.BitSheet

/-! Elementary rational widths, including total division and partial sums. -/
noncomputable section
open Finset
namespace FixedPoint.Bits
open Tariff
variable {x y : ℝ} {n m : ℕ}

theorem zero : Short 0 0 := shortInt int0 (by norm_num)
theorem one : Short 0 1 := shortInt int1 (by norm_num)
theorem test (p : Prop) : Short 0 (flag p) := by
  by_cases h : p
  · simpa [flag,h] using one
  · simpa [flag,h] using zero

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

theorem Short.bin (a : Short n x) (b : Short m y) (op : Bin) :
    Short (n+m+1) (op.act x y) := by
  cases op <;> simp only [Bin.act,max_def,min_def]
  · exact a.add b
  · exact a.sub b
  · exact (a.mul b).up (by omega)
  · exact (a.div b).up (by omega)
  · split <;> first | exact a.up (by omega) | exact b.up (by omega)
  · split <;> first | exact a.up (by omega) | exact b.up (by omega)
  all_goals exact (test _).up (by omega)
end FixedPoint.Bits
