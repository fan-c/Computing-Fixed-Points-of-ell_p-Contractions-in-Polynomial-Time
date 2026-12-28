import RationalEAH.Volume

noncomputable section
namespace PolyOracle.Provider
open Finset
open Matrix Ellipsoid EAH Approx
variable {n : ℕ}
variable {P : Window n} {rows : List (Row n)}
variable {u : Proxy n} {t : ℕ}

def axisCut (P : Window n) (u : Proxy n) (i j : Fin n) : ℚ :=
  if j=i then (if raw P u i + margin P ≤ P.lo i then 1 else -1) else 0

def next (P : Window n) (u : Proxy n) (g : Fin n → ℚ) := update u g (guard P g)

theorem Live.face (a : Live P rows t u) {i : Fin n} (k : side P u = some i) :
    Live P rows (t+1) (next P u (axisCut P u i)) := by
  refine a.push ⟨i,by simp [axisCut];split <;> norm_num⟩
    (a.count.trans (Nat.le_succ _)) a.alive (fun _ h => h) ?_
  intro e h x hx y hy
  have q := Fin.find_spec _ (show i ∈ Fin.find _ from k)
  obtain ⟨l,r⟩ := abs_le.mp (raw_ok a.good h i)
  obtain ⟨f,g⟩ := abs_le.mp (hy i)
  have p := a.good.gap
  have x₁ : (P.lo i:ℝ) ≤ x i := (hx.1 i).1
  have x₂ : x i ≤ (P.hi i:ℝ) := (hx.1 i).2
  by_cases z : raw P u i + margin P ≤ P.lo i
  · have v : (raw P u i:ℝ) + margin P ≤ P.lo i := by exact_mod_cast z
    rw [margin_eq] at v
    simpa [gradient,dotProduct,axisCut,z,ite_mul,apply_ite Rat.cast] using
      (show e.c i ≤ y i by linarith)
  have v : (P.hi i:ℝ) + margin P ≤ raw P u i := by exact_mod_cast q.resolve_left z
  rw [margin_eq] at v
  simpa [gradient,dotProduct,axisCut,z,ite_mul,apply_ite Rat.cast] using
    (show y i ≤ e.c i by linarith)

def LegalRow (P : Window n) (u : Proxy n) (r : Row n) :=
  r.pay (gradient (clip P u)) ≤ 0 ∧ ∀ i, |(r.g i:ℝ)| ≤ 2

theorem Lipschitz {r : Row n} (h : ∀ i, |(r.g i:ℝ)| ≤ 2) {ν : ℝ} {x y : Fin n → ℝ}
    (k : near ν x y) : r.pay x - r.pay y ≤ 2*(n:ℝ)*ν := by
  have g := lipschitz (I:=Fin n) (A:=Unit)
    ⟨fun _ => (r.c:ℝ),fun _ => gradient r.g,fun _ => h⟩ () k
  rw [Fintype.card_fin] at g
  exact g

theorem Live.submit (a : Live P rows t u) (k : side P u = none) {r : Row n}
    (h : LegalRow P u r) (f : ∃ x, Can P (rows++[r]) x) :
    Live P (rows++[r]) (t+1) (next P u r.g) := by
  have nz : ∃ i, r.g i ≠ 0 := by
    by_contra! e
    obtain ⟨x,_,l⟩ := f
    have g := l r (by simp)
    have v := h.1
    simp [Row.pay,e] at g v
    linarith [a.good.fee.1,show (r.c:ℝ) ≤ 0 by exact_mod_cast v]
  refine a.push nz (by simpa using a.count) f
    (fun _ e => ⟨e.1,fun j hj => e.2 j (by simp [hj])⟩) ?_
  intro e t₁ x hx y hy
  have b := Lipschitz h.2 (close a.good t₁ k)
  have c := Lipschitz h.2 hy
  have d : 2*(n:ℝ)*P.ν = (P.fee:ℝ)/2 := gap_exact a.good.dim _
  have m : r.pay e.c ≤ r.pay y := by linarith [hx.2 r (by simp),h.1,a.good.fee.1]
  exact le_of_add_le_add_left m

end PolyOracle.Provider
