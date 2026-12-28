import FixedPoint.Approximation
import FixedPoint.EAH

/-! Explicit finite coordinates of the polynomial block. The gradient bound
uses the total variation of the two signed endpoint coefficients on an axis. -/
noncomputable section
open Finset
namespace FixedPoint.Features
abbrev Key (S : ℕ) := Option (Fin S × Bool)

def coeff (q : Block) {S : ℕ} : Key S → ℝ
  | none => q.base
  | some (k,true) => q.plus k
  | some (k,false) => q.minus k

def ψ (z : ℝ) {S : ℕ} : Key S → ℝ
  | none => 1
  | some (k,true) => 1 + z^(k.val+1)
  | some (k,false) => 1 - z^(k.val+1)

def decode {S : ℕ} (x : Key S → ℝ) : Block :=
  ⟨x none, fun k => if h : k < S then x (some (⟨k,h⟩,true)) else 0,
    fun k => if h : k < S then x (some (⟨k,h⟩,false)) else 0⟩

variable {S : ℕ}

theorem count (S : ℕ) : Fintype.card (Key S) = 2*S+1 := by
  rw [Fintype.card_option, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, Nat.mul_comm]

theorem bounds {z : ℝ} (hz : |z| ≤ 1) (i : Key S) : 0 ≤ ψ z i ∧ ψ z i ≤ 2 := by
  rcases i with _|⟨k,t⟩
  · norm_num [ψ]
  have h : |z^(k.val+1)| ≤ 1 := by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) hz
  cases t <;> simp only [ψ] <;> constructor <;> linarith [(abs_le.mp h).1, (abs_le.mp h).2]

theorem decode_eq (x : Key S → ℝ) (i : Key S) : coeff (decode x) i = x i := by
  rcases i with _|⟨k,t⟩
  · rfl
  cases t <;> simp [coeff, decode, k.isLt]

theorem decode_feasible (x : Key S → ℝ) (h : ∀ i, |x i| ≤ 1) : (decode x).feasible := by
  refine ⟨h none,fun k => ?_,fun k => ?_⟩ <;> simp only [decode] <;>
    split <;> first | exact h _ | norm_num

theorem coeff_box {q : Block} (h : q.feasible) (i : Key S) : |coeff q i| ≤ 1 := by
  rcases i with _|⟨k,t⟩
  · exact h.1
  cases t
  · exact h.2.2 k
  · exact h.2.1 k

theorem eval (q : Block) (S : ℕ) (z : ℝ) :
    ∑ k : Key S, ψ z k * coeff q k = q.eval S z := by
  rw [Fintype.sum_option, Fintype.sum_prod_type, Block.eval, ← Fin.sum_univ_eq_sum_range]
  simp only [Fintype.sum_bool, ψ, coeff, one_mul]
  apply congrArg (q.base + ·)
  exact sum_congr rfl fun _ _ => by ring

variable {J E C H : Type} [Fintype J] [Fintype E] [Fintype C] [DecidableEq C]
  [Fintype H] [DecidableEq H]

/-- A coarse label d assigns the same block whenever the same endpoint is reused. -/
def slope (d : J → E → C) (c z : J → E → ℝ) (j : J) (l : C) (i : Key S) :=
  ∑ e, if d j e = l then c j e * ψ (z j e) i else 0

omit [Fintype J] [Fintype C] in
theorem slope_bound (d : J → E → C) (c z : J → E → ℝ)
    (hz : ∀ j e, |z j e| ≤ 1) (hc : ∀ j, ∑ e, |c j e| ≤ 1)
    (j : J) (l : C) (i : Key S) : |slope d c z j l i| ≤ 2 := by
  unfold slope
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine (sum_le_sum (g := fun e => |c j e| * 2) (fun e _ => ?_)).trans ?_
  · obtain ⟨hp,hu⟩ := bounds (hz j e) i
    split
    · rw [abs_mul, abs_of_nonneg hp]; exact mul_le_mul_of_nonneg_left hu (abs_nonneg _)
    · rw [abs_zero]; positivity
  · rw [← sum_mul]; linarith [hc j]

omit [Fintype J] in
theorem axis_eq (d : J → E → C) (c z : J → E → ℝ) (q : J → C → Block) (S : ℕ)
    (j : J) :
    (∑ l, ∑ i : Key S, slope d c z j l i * coeff (q j l) i) =
      ∑ e, c j e * (q j (d j e)).eval S (z j e) := by
  unfold slope
  simp only [sum_mul, ite_mul, zero_mul]
  rw [sum_congr rfl (fun l _ => sum_comm (s := univ) (t := univ)
    (f := fun i e => if d j e = l then c j e * ψ (z j e) i * coeff (q j l) i else 0))]
  rw [sum_comm]
  apply sum_congr rfl
  intro e _
  rw [sum_eq_single (d j e)]
  · simp only [if_true, mul_assoc, ← mul_sum, eval]
  · intro l _ hne
    simp [Ne.symm hne]
  · simp

abbrev Columns (H J C : Type) (S : ℕ) := H × J × C × Key S

def gradient (d : J → E → C) (c z : J → E → ℝ) (h : H) (i : Columns H J C S) : ℝ :=
  if h = i.1 then slope d c z i.2.1 i.2.2.1 i.2.2.2 else 0

omit [Fintype H] [Fintype J] [Fintype C] in
theorem gradient_bound (d : J → E → C) (c z : J → E → ℝ)
    (hz : ∀ j e, |z j e| ≤ 1) (hc : ∀ j, ∑ e, |c j e| ≤ 1)
    (h : H) (i : Columns H J C S) : |gradient d c z h i| ≤ 2 := by
  unfold gradient
  split
  · exact slope_bound d c z hz hc _ _ _
  · norm_num

theorem gradient_eq (d : J → E → C) (c z : J → E → ℝ)
    (h : H) (q : H → J → C → Block) (S : ℕ) :
    (∑ i : Columns H J C S, gradient d c z h i *
      coeff (q i.1 i.2.1 i.2.2.1) i.2.2.2) =
      pairing c (fun j e => (q h j (d j e)).eval S (z j e)) := by
  rw [Fintype.sum_prod_type, sum_eq_single h]
  · simp only [gradient, if_true, Fintype.sum_prod_type, pairing]
    exact sum_congr rfl (fun j _ => axis_eq d c z (q h) S j)
  · intro l _ hl
    simp [gradient, Ne.symm hl]
  · simp

end FixedPoint.Features
