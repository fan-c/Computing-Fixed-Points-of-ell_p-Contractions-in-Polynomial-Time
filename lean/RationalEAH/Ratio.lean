import RationalEAH.Linear

noncomputable section
namespace PolyOracle.Provider
open Finset EAH LP


structure Good {n : ℕ} (P : Window n) : Prop where
  dim : 0 < n
  valid : ∀ i, -2 ≤ P.box.lo i ∧ P.box.lo i ≤ P.box.hi i ∧ P.box.hi i ≤ 2
  fee : 0 < (P.fee:ℝ) ∧ (P.fee:ℝ) ≤ 1

abbrev Dual {n : ℕ} (P : Window n) (rows : List (Row n)) :=
  Refutation (rhs P rows) (coeff rows)


variable {n : ℕ} {P : Window n} {rows : List (Row n)}

variable (a : Dual P rows)

def portion := ∑ i : Fin rows.length, a.law.w (.inl i)
def fraction (i : Fin rows.length) :=
  a.w (.inl i) / ∑ j : Fin rows.length, a.w (.inl j)

def sendLaw := (1:ℚ) :: List.ofFn (fraction a)

theorem fraction_eq (i : Fin rows.length) :
    (fraction a i:ℝ) = a.law.w (.inl i) / portion a := by
  simp [fraction,portion,a.read]

theorem negative (x : Fin n → ℝ) :
    a.law.avg (eval (rhs P rows) (coeff rows) x) < 0 := by
  unfold eval
  rw [Law.add,Law.sum]
  simp only [Law.right,a.zero,zero_mul,sum_const_zero,add_zero]
  exact a.neg

theorem lost (x : Fin n → ℝ) (h : P.box.inside x) :
    (∑ i : Fin rows.length, a.law.w (.inl i)*((rows.get i).pay x-2*P.fee)) < 0 := by
  have e := negative a x
  rw [Law.avg,Fintype.sum_sum_type,Fintype.sum_sum_type] at e
  simp only [slack_lo,slack_hi,slack_row] at e
  have l : 0 ≤ ∑ i : Fin n, a.law.w (.inr (.inl i)) * (x i-P.lo i) :=
    sum_nonneg fun i _ => mul_nonneg (a.law.pos _) (sub_nonneg.mpr (h i).1)
  have r : 0 ≤ ∑ i : Fin n, a.law.w (.inr (.inr i)) * (P.hi i-x i) :=
    sum_nonneg fun i _ => mul_nonneg (a.law.pos _) (sub_nonneg.mpr (h i).2)
  linarith

theorem portion_pos (p : Good P) : 0 < portion a := by
  by_contra! e
  have w (i : Fin rows.length) : a.law.w (.inl i) = 0 :=
    le_antisymm ((single_le_sum (s:=univ) (f:=fun j : Fin rows.length => a.law.w (.inl j))
      (fun _ _ => a.law.pos _) (mem_univ i)).trans e) (a.law.pos _)
  have t := lost a P.box.lo fun j => ⟨le_rfl,(p.valid j).2.1⟩
  simp [w] at t

theorem fraction_total (p : Good P) : (∑ i, (fraction a i:ℝ)) = 1 := by
  simp only [fraction_eq,← sum_div]
  exact div_self (portion_pos a p).ne'

theorem fraction_pay (p : Good P) (x : Fin n → ℝ) (h : P.box.inside x) :
    (∑ i : Fin rows.length, (fraction a i:ℝ)*(rows.get i).pay x) ≤ 2*(P.fee:ℝ) := by
  simp only [fraction_eq,div_mul_eq_mul_div,← sum_div]
  apply (div_le_iff₀ (portion_pos a p)).mpr
  have t := lost a x h
  simp only [mul_sub,sum_sub_distrib,← sum_mul] at t
  rw [mul_comm _ (portion a),portion]
  linarith

include a in
theorem nonempty_rows (p : Good P) : 0 < rows.length := by
  by_contra! h
  have l : IsEmpty (Fin rows.length) := ⟨fun i => (Nat.not_lt_zero _ (i.isLt.trans_le h)).elim⟩
  have := portion_pos a p
  simp [portion] at this

end PolyOracle.Provider
