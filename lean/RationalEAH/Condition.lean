import RationalEAH.Proxy
import RationalEAH.Width

noncomputable section
namespace PolyOracle.Provider
open Finset
open Matrix Ellipsoid EAH Approx
variable {n : ℕ}
variable {P : Window n} {rows : List (Row n)}

def Window.ν (P : Window n) := tolerance n P.fee
def Window.N (P : Window n) := calls n P.fee
def scale (P : Window n) := 4*n*P.fee.den
def guard (P : Window n) (g : Fin n → ℚ) := scale P * ∑ i, (g i).den

theorem min_fraction {q : ℚ} (h : q ≠ 0) : 1/(q.den:ℝ) ≤ |(q:ℝ)| := by
  have v : (q:ℝ) ≠ 0 := by exact_mod_cast h
  rw [Rat.cast_def] at v ⊢
  have p : (0:ℝ) < q.den := by exact_mod_cast q.den_pos
  have k : q.num ≠ 0 := by intro e; simp [e] at v
  rw [abs_div,abs_of_pos p]
  exact div_le_div_of_nonneg_right (by exact_mod_cast Int.one_le_abs k) p.le

theorem Good.positive (h : Good P) : 0 < scale P := by
  have := h.dim
  have := P.fee.den_pos
  unfold scale; positivity

theorem Good.resolution (h : Good P) : 1/((scale P):ℝ) ≤ P.ν := by
  have p : P.fee ≠ 0 := by exact_mod_cast h.fee.1.ne'
  have v := min_fraction p
  rw [abs_of_pos h.fee.1] at v
  rw [Window.ν,tolerance,scale]
  push_cast
  rw [mul_comm (4*(n:ℝ)),← div_div]
  exact div_le_div_of_nonneg_right v (by positivity)

theorem Good.gap (h : Good P) : 0 < P.ν := (by have := h.positive; positivity : (0:ℝ) < 1/((scale P):ℝ)) |>.trans_le h.resolution

theorem support {v z : Fin n → ℝ} (h : z ⬝ᵥ z ≤ 1) :
    v ⬝ᵥ z ≤ Real.sqrt (v ⬝ᵥ v) := by
  by_cases e : v = 0
  · simp [e]
  have p : 0 < v ⬝ᵥ v := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp e
    exact sum_pos' (fun j _ => mul_self_nonneg (v j)) ⟨i,mem_univ _,mul_self_pos.mpr hi⟩
  have t := unit_norm (direction_spec _ e).1 h
  rw [direction,smul_dotProduct,smul_eq_mul,inv_mul_le_iff₀ (Real.sqrt_pos.mpr p),mul_one] at t
  exact t

theorem extent {e : Shape (Fin n)} {x : Fin n → ℝ} (g : Fin n → ℝ)
    (h : 0 < P.ν) (keep : ∀ y, near P.ν x y → y ∈ body e) (i : Fin n) :
    P.ν * |g i| ≤ Real.sqrt ((g ᵥ* e.A) ⬝ᵥ (g ᵥ* e.A)) := by
  let u : Fin n → ℝ := fun j => if j=i then P.ν else 0
  have sm (j) : |u j| ≤ P.ν := by
    unfold u
    split
    · exact (abs_of_pos h).le
    simpa using h.le
  obtain ⟨a,h₁,e₁⟩ := keep (x+u) (fun j => by simpa using sm j)
  obtain ⟨b,h₂,e₂⟩ := keep (x-u) (fun j => by simpa using sm j)
  have f := congrArg (fun t => g ⬝ᵥ t) e₁
  have k := congrArg (fun t => g ⬝ᵥ t) e₂
  have w : g ⬝ᵥ u = g i * P.ν := by simp [u,dotProduct,mul_ite]
  simp only [dotProduct_add,dotProduct_sub,dotProduct_mulVec,w] at f k
  have r (z : Fin n → ℝ) (hz : z ⬝ᵥ z ≤ 1) :=
    support (v:=g ᵥ* e.A) (z:=-z) (by simpa using hz)
  have ra := r a h₁
  have rb := r b h₂
  rw [dotProduct_neg] at ra rb
  rcases le_total 0 (g i) with t|t
  · rw [abs_of_nonneg t];linarith [support (v:=g ᵥ* e.A) h₁]
  rw [abs_of_nonpos t];linarith [support (v:=g ᵥ* e.A) h₂]

theorem conditioned {e : Shape (Fin n)} {x : Fin n → ℝ} (p : Good P)
    (keep : ∀ y, near P.ν x y → y ∈ body e) {g : Fin n → ℚ} (nz : ∃ i, g i ≠ 0) :
    0 < guard P g ∧ 1/((guard P g):ℝ) ≤
      Real.sqrt ((gradient g ᵥ* e.A) ⬝ᵥ (gradient g ᵥ* e.A)) := by
  obtain ⟨i,hi⟩ := nz
  have t : (g i).den ≤ ∑ j, (g j).den := single_le_sum (f:=fun j => (g j).den)
    (fun _ _ => Nat.zero_le _) (mem_univ i)
  refine ⟨Nat.mul_pos p.positive ((g i).den_pos.trans_le t),?_⟩
  refine le_trans ?_ (extent (gradient g) p.gap keep i)
  have b := mul_le_mul p.resolution (min_fraction hi)
    (by positivity) p.gap.le
  rw [div_mul_div_comm,one_mul] at b
  refine le_trans ?_ b
  rw [guard,Nat.cast_mul]
  exact one_div_le_one_div_of_le (mul_pos (by exact_mod_cast p.positive)
    (by exact_mod_cast (g i).den_pos)) (mul_le_mul_of_nonneg_left (by exact_mod_cast t) (by positivity))

end PolyOracle.Provider
