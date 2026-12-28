import RationalEAH.Shape

noncomputable section
namespace PolyOracle.Provider
open Finset EAH LP

structure Window (n : ℕ) where
  lo : Fin n → ℚ
  hi : Fin n → ℚ
  fee : ℚ

structure Row (n : ℕ) where
  c : ℚ
  g : Fin n → ℚ


variable {n : ℕ} {P : Window n} {rows : List (Row n)}

def Window.box (P : Window n) : Box (Fin n) := ⟨fun j => P.lo j,fun j => P.hi j⟩
def Row.pay (r : Row n) (x : Fin n → ℝ) := (r.c:ℝ) + ∑ j, (r.g j:ℝ) * x j
def Can (P : Window n) (rows : List (Row n)) (x : Fin n → ℝ) :=
  P.box.inside x ∧ ∀ r ∈ rows, 2*(P.fee:ℝ) ≤ r.pay x

abbrev Indices (n m : ℕ) := Fin m ⊕ Fin n ⊕ Fin n

def rhs (P : Window n) (rows : List (Row n)) : Indices n rows.length → ℚ
  | .inl i => (rows.get i).c - 2*P.fee
  | .inr (.inl j) => -P.lo j
  | .inr (.inr j) => P.hi j

def coeff (rows : List (Row n)) : Indices n rows.length → Fin n → ℚ
  | .inl i => (rows.get i).g
  | .inr (.inl j) => fun k => if k=j then 1 else 0
  | .inr (.inr j) => fun k => if k=j then -1 else 0

theorem slack_row (x : Fin n → ℝ) (i : Fin rows.length) :
    eval (rhs P rows) (coeff rows) x (.inl i) = (rows.get i).pay x - 2*(P.fee:ℝ) := by
  simp [eval,rhs,coeff,Row.pay]
  ring

theorem slack_lo (x : Fin n → ℝ) (j : Fin n) :
    eval (rhs P rows) (coeff rows) x (.inr (.inl j)) = x j - P.lo j := by
  simp [eval,rhs,coeff,apply_ite Rat.cast,ite_mul];ring

theorem slack_hi (x : Fin n → ℝ) (j : Fin n) :
    eval (rhs P rows) (coeff rows) x (.inr (.inr j)) = P.hi j - x j := by
  simp [eval,rhs,coeff,apply_ite Rat.cast,ite_mul,sub_eq_add_neg]

theorem can_iff (x : Fin n → ℝ) :
    (∀ i, 0 ≤ eval (rhs P rows) (coeff rows) x i) ↔ Can P rows x := by
  constructor
  · intro h
    refine ⟨fun j => ⟨?_,?_⟩,fun r hr => ?_⟩
    · exact sub_nonneg.mp ((slack_lo (P:=P) (rows:=rows) x j) ▸ h (.inr (.inl j)))
    · exact sub_nonneg.mp ((slack_hi (P:=P) (rows:=rows) x j) ▸ h (.inr (.inr j)))
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hr
    exact sub_nonneg.mp ((slack_row (P:=P) x i) ▸ h (.inl i))
  · rintro ⟨h,g⟩ (i|j|j)
    · rw [slack_row];exact sub_nonneg.mpr (g _ (List.get_mem _ _))
    · rw [slack_lo];exact sub_nonneg.mpr (h j).1
    rw [slack_hi];exact sub_nonneg.mpr (h j).2

end PolyOracle.Provider
