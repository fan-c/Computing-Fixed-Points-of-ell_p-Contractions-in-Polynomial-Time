import RationalEAH.Root

noncomputable section
namespace PolyOracle.Approx
open Finset
open Matrix Ellipsoid EAH
variable {n : ℕ}

def total : {n : ℕ} → (Fin n → Wire) → Wire
  | 0, _ => lit 0
  | n+1, f => plus (f 0) (total (n:=n) (fun i => f i.succ))

theorem sum_names {a : Fin n → Wire} {x : Fin n → ℝ}
    (h : ∀ i, Names (a i) (x i)) : Names (total a) (∑ i, x i) := by
  induction n with
  | zero => simpa [total] using z
  | succ n ih =>
    rw [Fin.sum_univ_succ,total]
    exact (h _).plus (ih fun i => h i.succ)

def axisW (n : ℕ) := if n = 1 then lit 1 else root 2 (lit (1-(1/(n:ℚ))^2))

theorem axis_lower (p : 0 < n) : (1:ℝ)/2 ≤ axis n := by
  rw [axis]
  split
  · norm_num
  next h =>
    have q : 2 ≤ (n:ℝ) := by
      have hn : n ≠ 1 := by exact_mod_cast h
      exact_mod_cast (show 2 ≤ n by omega)
    have u : 1/(n:ℝ) ≤ 1/2 := by gcongr
    have l : (1/(n:ℝ))^2 ≤ (1/2)^2 := by gcongr
    exact (Real.le_sqrt (by norm_num) (by linarith)).mpr (by linarith)

theorem axis_names (p : 0 < n) : Names (axisW n) (axis n) := by
  have h := axis_lower p
  rw [axis] at h ⊢
  rw [axisW]
  by_cases e : n = 1
  · simp only [e,Nat.cast_one,if_true];exact o
  have u : (n:ℝ) ≠ 1 := by exact_mod_cast e
  rw [if_neg u] at h
  rw [if_neg u,if_neg e]
  have pos := Real.sqrt_pos.mp (lt_of_lt_of_le (by norm_num) h)
  apply Names.root _ (by decide) pos.le (by simpa using h)
  convert literal ((1:ℚ)-(1/(n:ℚ))^(2:ℕ)) using 1
  push_cast
  ring

def directed (B : ℕ) (v : Fin n → Wire) :=
  let len := root B (total fun i => times (v i) (v i))
  fun i => times (reciprocal B len) (v i)

theorem directed_names {B : ℕ} {w : Fin n → Wire} {v : Fin n → ℝ}
    (p : 0 < B) (h : ∀ i, Names (w i) (v i))
    (r : 1/(B:ℝ) ≤ Real.sqrt (v ⬝ᵥ v)) (i : Fin n) :
    Names (directed B w i) (direction v i) := by
  have g : 0 ≤ v ⬝ᵥ v := sum_nonneg fun _ _ => mul_self_nonneg _
  have t := sum_names (fun j => (h j).times (h j))
  exact ((t.root p g r).reciprocal p r).times (h i)

def expand (u : Fin n → Wire) (i j : Fin n) :=
  let a := axisW n
  let l := minus (times a (lit (1+1/(n:ℚ))⁻¹)) (lit 1)
  times (reciprocal 2 a)
    (plus (lit (if i = j then 1 else 0)) (times (times l (u i)) (u j)))

theorem expand_names {w : Fin n → Wire} {u : Fin n → ℝ} (p : 0 < n)
    (h : ∀ i, Names (w i) (u i)) (i j : Fin n) :
    Names (expand w i j) (stretch u (axis n) (1/n) i j) := by
  have q : Names (lit (1+1/(n:ℚ))⁻¹) (1+1/(n:ℝ))⁻¹ := by
    simpa using literal (1+1/(n:ℚ))⁻¹
  have a := axis_names p
  have l := ((a.times q).minus o)
  have y : Names (lit (if i = j then 1 else 0)) (if i = j then 1 else 0) := by
    split
    · exact o
    exact z
  have k := (a.reciprocal (B:=2) (by decide) (by simpa using axis_lower p)).times
    (y.plus ((l.times (h i)).times (h j)))
  simpa [expand,stretch,Matrix.mul_apply,Matrix.one_apply,div_eq_mul_inv,mul_assoc] using k

end PolyOracle.Approx
