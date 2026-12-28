import RationalEAH.Matrix

noncomputable section
namespace PolyOracle.Provider
open Finset
open Matrix Ellipsoid EAH Approx
variable {n : ℕ}

structure Proxy (n : ℕ) where
  c : Fin n → Wire
  A : Fin n → Fin n → Wire

structure Tracks (u : Proxy n) (e : Shape (Fin n)) : Prop where
  vec : ∀ i, Names (u.c i) (e.c i)
  mat : ∀ i j, Names (u.A i j) (e.A i j)

def first (n : ℕ) : Proxy n :=
  ⟨fun _ => lit 0,fun i j => times (times (lit 3) (root 1 (lit n)))
    (lit (if i=j then 1 else 0))⟩
def initial (n : ℕ) : Shape (Fin n) := ⟨0,radius n • 1⟩

theorem first_tracks (p : 0 < n) : Tracks (first n) (initial n) := by
  refine ⟨fun _ => z,fun i j => ?_⟩
  have h : Names (lit n) (n:ℝ) := by simpa using literal n
  have m : 1/(1:ℕ) ≤ Real.sqrt (n:ℝ) := by
    have l : (1:ℝ) ≤ n := by exact_mod_cast p
    exact (Real.le_sqrt (by norm_num) (by positivity)).mpr (by simpa using l)
  have a := (literal 3).times (h.root (by decide) (by positivity) m)
  have y : Names (lit (if i = j then 1 else 0)) (if i = j then 1 else 0) := by
    split
    · exact o
    exact z
  simpa [first,initial,radius,Matrix.one_apply] using a.times y

def gradient (g : Fin n → ℚ) : Fin n → ℝ := fun i => g i
def project (u : Proxy n) (g : Fin n → ℚ) (j : Fin n) :=
  total fun i => times (lit (g i)) (u.A i j)

def coef (n : ℕ) : ℚ := (1/(n:ℚ))/(1+1/(n:ℚ))
def update (u : Proxy n) (g : Fin n → ℚ) (B : ℕ) : Proxy n :=
  let v := directed B (project u g)
  ⟨fun i => plus (u.c i) (total fun j => times (u.A i j) (times (lit (coef n)) (v j))),
    fun i k => total fun j => times (u.A i j) (expand v j k)⟩

theorem update_tracks {u : Proxy n} {e : Shape (Fin n)} {g : Fin n → ℚ} {B : ℕ}
    (h : Tracks u e) (p : 0 < n) (b : 0 < B)
    (bound : 1/(B:ℝ) ≤ Real.sqrt ((gradient g ᵥ* e.A) ⬝ᵥ (gradient g ᵥ* e.A))) :
    Tracks (update u g B) (advance e (gradient g)) := by
  let v := gradient g ᵥ* e.A
  have vne : gradient g ᵥ* e.A ≠ 0 := by
    intro f
    rw [f,zero_dotProduct,Real.sqrt_zero] at bound
    exact (not_le.mpr (by positivity)) bound
  have q (j) : Names (project u g j) (v j) :=
    sum_names (fun i => (literal (g i)).times (h.mat i j))
  have z := directed_names b q bound
  have c : Names (lit (coef n)) ((1/(n:ℝ))/(1+1/n)) := by simpa [coef] using literal (coef n)
  rw [advance,if_neg vne]
  simp only [Fintype.card_fin]
  refine ⟨fun i => ?_,fun i k => ?_⟩
  · exact (h.vec i).plus (sum_names (fun j => (h.mat i j).times (c.times (z j))))
  · exact sum_names (fun j => (h.mat i j).times (expand_names p z j k))

end PolyOracle.Provider
