import RationalEAH.Grid

noncomputable section
namespace PolyOracle.Provider
open Finset
open Matrix Ellipsoid EAH Approx
variable {n : ℕ}
variable {P : Window n} {rows : List (Row n)}
variable {u : Proxy n} {t : ℕ}

def size (n t : ℕ) : ℝ := (8*(n:ℝ))^(t+1)
def Small (t : ℕ) (e : Shape (Fin n)) : Prop :=
  (∀ i, |e.c i| ≤ size n t) ∧ ∀ i j, |e.A i j| ≤ size n t

theorem small_initial (p : 0 < n) : Small 0 (initial n) := by
  have a : (1:ℝ) ≤ n := by exact_mod_cast p
  have h : Real.sqrt (n:ℝ) ≤ (n:ℝ) := Real.sqrt_le_iff.mpr ⟨by positivity,by nlinarith⟩
  refine ⟨fun i => by simp [initial,size],fun i j => ?_⟩
  simp only [initial,Matrix.smul_apply,Matrix.one_apply,smul_eq_mul,radius,size,Nat.zero_add,pow_one]
  split
  · rw [mul_one,abs_of_nonneg (by positivity)];linarith
  · simp

theorem stretch_small (p : 0 < n) {v : Fin n → ℝ} (h : v ⬝ᵥ v = 1) (i j : Fin n) :
    |stretch v (axis n) (1/n) i j| ≤ 4 := by
  have low := axis_lower p
  have up : axis n ≤ 1 := by
    rw [axis]
    split
    · exact le_rfl
    exact Real.sqrt_le_iff.mpr ⟨by norm_num,by nlinarith [sq_nonneg (1/(n:ℝ))]⟩
  have ip : |(axis n)⁻¹| ≤ 2 := by
    rw [abs_of_pos (inv_pos.mpr (by linarith)),inv_le_iff_one_le_mul₀ (by linarith)]
    linarith
  have l : |axis n/(1+1/(n:ℝ))-1| ≤ 1 := by
    have a := div_nonneg (show 0 ≤ axis n by linarith) (show 0 ≤ 1+1/(n:ℝ) by positivity)
    have b := div_le_self (show 0 ≤ axis n by linarith)
      (show 1 ≤ 1+1/(n:ℝ) by simp)
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have y : |v i * v j| ≤ 1 := by
    rw [abs_mul]
    simpa using mul_le_mul (coord h.le i) (coord h.le j) (abs_nonneg _) zero_le_one
  simp only [stretch,Matrix.smul_apply,Matrix.add_apply,Matrix.one_apply,Matrix.mul_apply,
    replicateCol_apply,replicateRow_apply,Fintype.sum_unique,Pi.smul_apply,smul_eq_mul]
  rw [abs_mul,mul_assoc (axis n / _ - 1)]
  have b := abs_add_le (if i=j then (1:ℝ) else 0) ((axis n/(1+1/(n:ℝ))-1)*(v i*v j))
  rw [abs_mul] at b
  have m := mul_le_mul l y (abs_nonneg _) zero_le_one
  have e : |if i=j then (1:ℝ) else 0| ≤ 1 := by split <;> norm_num
  exact (mul_le_mul ip (b.trans (show _ ≤ 2 by linarith)) (abs_nonneg _) (by norm_num)).trans
    (by norm_num)

theorem sum_abs {x : Fin n → ℝ} {a : ℝ} (h : ∀ j, |x j| ≤ a) :
    |∑ j, x j| ≤ (n:ℝ)*a := by
  exact (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (g:=fun _ => a) (fun j _ => h j)).trans_eq
    (by simp))

theorem small_update (p : 0 < n) {e : Shape (Fin n)} (s : Small t e) (g : Fin n → ℝ) :
    Small (t+1) (advance e g) := by
  have l : (1:ℝ) ≤ n := by exact_mod_cast p
  have a : 0 ≤ size n t := by unfold size;positivity
  have v : size n (t+1) = size n t*(8*(n:ℝ)) := pow_succ _ _
  have b : size n t ≤ size n t * n := le_mul_of_one_le_right a l
  rw [advance]
  split
  next h =>
    have m : size n t ≤ size n (t+1) := by rw [v];linarith
    exact ⟨fun i => (s.1 i).trans m,fun i j => (s.2 i j).trans m⟩
  next h =>
    have k := (direction_spec _ h).1
    have q : |(1/(n:ℝ))/(1+1/n)| ≤ 1 := by
      rw [abs_of_nonneg (by positivity),div_le_iff₀ (by positivity)];linarith
    simp only [Small,Pi.add_apply,Matrix.mulVec,dotProduct,Pi.smul_apply,smul_eq_mul,
      Matrix.mul_apply,Fintype.card_fin]
    constructor
    · intro i
      refine (abs_add_le _ _).trans ((add_le_add (s.1 i) (sum_abs (a:=size n t) ?_)).trans ?_)
      · intro j
        rw [abs_mul,abs_mul]
        exact (mul_le_mul (s.2 i j) (mul_le_mul q (coord k.le j) (abs_nonneg _) zero_le_one)
          (by positivity) a).trans (by simp)
      rw [v];linarith
    intro i j
    refine (sum_abs (a:=size n t*4) ?_).trans ?_
    · intro r
      rw [abs_mul]
      exact mul_le_mul (s.2 i r) (stretch_small p k r j) (abs_nonneg _) a
    rw [v];linarith

end PolyOracle.Provider
