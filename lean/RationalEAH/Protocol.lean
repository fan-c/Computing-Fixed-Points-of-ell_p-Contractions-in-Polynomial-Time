import RationalEAH.Budget

noncomputable section
namespace PolyOracle.Provider
open Finset
open Matrix Ellipsoid EAH Approx
variable {n : ℕ}
variable {P : Window n} {rows : List (Row n)}
variable {u : Proxy n} {t : ℕ}
open LP Bits

def Waiting (P : Window n) (rows : List (Row n)) (u : Proxy n) :=
  (∃ t, Live P rows t u) ∧ side P u = none

theorem Waiting.room (a : Waiting P rows u) : rows.length < P.N := by
  obtain ⟨t,h⟩ := a.1
  exact h.count.trans_lt h.room

theorem Waiting.good (a : Waiting P rows u) : Good P := by
  obtain ⟨_,h⟩ := a.1
  exact h.good

theorem ready (a : Live P rows t u) : Waiting P rows (seek P (fuel P) u).1 := by
  obtain ⟨v,r⟩ := seek_ok a ((enough a.good).trans (Nat.le_add_left _ t))
  exact ⟨⟨_,v⟩,r⟩

def beginGame (P : Window n) := (seek P (fuel P) (first n)).1

theorem begin_ok (p : Good P) : Waiting P [] (beginGame P) := ready (start p)

def slots (n m : ℕ) : List (Indices n m) :=
  List.ofFn Sum.inl ++ List.ofFn (fun i => Sum.inr (Sum.inl i)) ++
    List.ofFn (fun i => Sum.inr (Sum.inr i))

theorem slots_all {m : ℕ} (i : Indices n m) : i ∈ slots n m := by
  rcases i with i|i|i <;> simp [slots,List.mem_ofFn]

theorem slots_len {m : ℕ} : (slots n m).length = m+2*n := by
  simp [slots];omega

structure Recovered (P : Window n) (rows : List (Row n))
    (w : Fin rows.length → ℚ) : Prop where
  length : rows.length ≤ P.N
  nonempty : 0 < rows.length
  nonneg : ∀ i, 0 ≤ (w i:ℝ)
  total : (∑ i, (w i:ℝ)) = 1
  bound : ∀ x, P.box.inside x →
    (∑ i, (w i:ℝ) * (rows.get i).pay x) ≤ 2*(P.fee:ℝ)
  sparse : Fintype.card {i // 0 < (w i:ℝ)} ≤ n+1
  short : ∀ {H b : ℕ}, 1024 ≤ H → H ≤ b → n ≤ H → rows.length ≤ H →
    (∀ r ∈ rows, ∀ j, Short b (r.g j)) → ∀ i, Short (b*H^6) (w i)

theorem normalized (p : Good P) (l : rows.length ≤ P.N) (a : Dual P rows) :
    Recovered P rows (fraction a) := by
  refine ⟨l,nonempty_rows a p,fun i => ?_,fraction_total a p,fraction_pay a p,?_,
    fun h b d m v j => fraction_short a h b d m v j⟩
  · rw [fraction_eq]
    exact div_nonneg (a.law.pos _) (portion_pos a p).le
  have f : ∀ i : {i // 0 < (fraction a i:ℝ)}, 0 < a.law.w (.inl i.val) := by
    intro i
    have g := i.property
    rw [fraction_eq,lt_div_iff₀ (portion_pos a p),zero_mul] at g
    exact g
  let g := fun i : {i // 0 < (fraction a i:ℝ)} =>
    (⟨.inl i.val,f i⟩ : a.law.Support)
  have inj : Function.Injective g := fun _ _ e => Subtype.ext (Sum.inl.inj (congrArg Subtype.val e))
  exact (Fintype.card_le_of_injective g inj).trans (by simpa using a.basic.card)

inductive Answer {n : ℕ} (rows : List (Row n))
  | ask (u : Proxy n)
  | finish (w : Fin rows.length → ℚ)

def exchange (L : Solver) (P : Window n) (rows : List (Row n)) (u : Proxy n) (r : Row n) :
    Answer (rows ++ [r]) :=
  match alternative L (rhs P (rows++[r])) (coeff (rows++[r])) (slots n _) slots_all with
  | .yes _ => .ask (seek P (fuel P) (next P u r.g)).1
  | .no a => .finish (fraction a)

def conforms (P : Window n) {rows : List (Row n)} : Answer rows → Prop
  | .ask v => Waiting P rows v
  | .finish w => Recovered P rows w

theorem exchange_ok (L : Solver) (a : Waiting P rows u) {r : Row n} (h : LegalRow P u r) :
    conforms P (exchange L P rows u r) := by
  unfold exchange
  split
  next f _ =>
    obtain ⟨x,k⟩ := f
    obtain ⟨t,v⟩ := a.1
    exact ready (v.submit a.2 h ⟨x,(can_iff x).mp k⟩)
  next y _ =>
    exact normalized a.good (by simpa using (show rows.length+1 ≤ P.N from a.room)) y

end PolyOracle.Provider
