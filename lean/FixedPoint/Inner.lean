import FixedPoint.Minty

/-! The outward split, the inner response and the signed boundary certificate.
    J indexes axes, E indexes endpoints on each axis, X indexes the support of the inner law. -/
noncomputable section
open Finset
namespace FixedPoint
variable {J E X : Type} [Fintype J] [Fintype E] [DecidableEq E] [Fintype X]

structure Cell (J E : Type) where
  lo : J → E
  hi : J → E

def leftPart (a x g : ℝ) := if x = a then min g 0 else 0
def rightPart (b x g : ℝ) := if x = b then max g 0 else 0
def tangent (a b x g : ℝ) := g - (leftPart a x g + rightPart b x g)

theorem split_bounds {a b x g : ℝ} (hab : a < b) (hg : |g| ≤ 1) :
    leftPart a x g ≤ 0 ∧ 0 ≤ rightPart b x g ∧
    |leftPart a x g| + |rightPart b x g| ≤ 1 ∧ |tangent a b x g| ≤ 1 := by
  unfold tangent leftPart rightPart
  by_cases hx : x = a
  · subst x
    rcases le_total g 0 with h | h
    · simp [hab.ne, h, hg]
    · simp [hab.ne, min_eq_right h, hg]
  · by_cases hy : x = b
    · rcases le_total g 0 with h | h
      · simp [hy, hab.ne', max_eq_right h, hg]
      · simp [hy, hab.ne', h, hg]
    · simp [hx, hy, hg]

theorem inner_axis {a b x g q δ : ℝ} (hab : a < b) (hg : |g| ≤ 1) (hδ : 0 ≤ δ)
    (choice : (x = a ∧ q ≤ 0) ∨ (x = b ∧ 0 ≤ q) ∨ |q| ≤ δ) :
    tangent a b x g * q ≤ δ := by
  rcases choice with ⟨rfl, h⟩ | ⟨rfl, h⟩ | h
  · refine (mul_nonpos_of_nonneg_of_nonpos ?_ h).trans hδ
    simp [tangent, leftPart, rightPart, hab.ne]
  · refine (mul_nonpos_of_nonpos_of_nonneg ?_ h).trans hδ
    simp [tangent, leftPart, rightPart, hab.ne']
  · refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg q) (split_bounds hab hg).2.2.2).trans h

/-- A continuous guess permits the two endpoint branches or an exact root. -/
theorem response_exists {a b : ℝ} (hab : a < b) (Q : ℝ → ℝ)
    (hc : ContinuousOn Q (Set.Icc a b)) :
    ∃ x ∈ Set.Icc a b, (x = a ∧ Q x ≤ 0) ∨ (x = b ∧ 0 ≤ Q x) ∨ Q x = 0 := by
  by_cases ha : Q a ≤ 0
  · exact ⟨a, ⟨le_rfl, hab.le⟩, Or.inl ⟨rfl, ha⟩⟩
  by_cases hb : 0 ≤ Q b
  · exact ⟨b, ⟨hab.le, le_rfl⟩, Or.inr (Or.inl ⟨rfl, hb⟩)⟩
  obtain ⟨x, hx, h⟩ := intermediate_value_Icc' hab.le hc
    (show (0:ℝ) ∈ Set.Icc (Q b) (Q a) from ⟨le_of_not_ge hb, le_of_not_ge ha⟩)
  exact ⟨x, hx, Or.inr (Or.inr h)⟩

def pairing (c t : J → E → ℝ) : ℝ := ∑ j, ∑ e, c j e * t j e

def weightOne (a b e : E) (l u : ℝ) :=
  (if e = a then l else 0) + (if e = b then u else 0)

theorem weightOne_pair (a b : E) (l u : ℝ) (t : E → ℝ) :
    ∑ e, weightOne a b e l u * t e = l * t a + u * t b := by
  simp [weightOne, add_mul, sum_add_distrib, ite_mul]

theorem weightOne_norm (a b : E) (l u : ℝ) :
    ∑ e, |weightOne a b e l u| ≤ |l| + |u| := by
  unfold weightOne
  refine (sum_le_sum fun e _ => abs_add_le _ _).trans_eq ?_
  simp [sum_add_distrib, apply_ite abs]

namespace Cell
variable (I : Cell J E) (v : J → E → ℝ)

def par (x g : J → ℝ) (j : J) :=
  tangent (v j (I.lo j)) (v j (I.hi j)) (x j) (g j)

def edge (x g : J → ℝ) (j : J) (e : E) :=
  weightOne (I.lo j) (I.hi j) e (leftPart (v j (I.lo j)) (x j) (g j))
    (rightPart (v j (I.hi j)) (x j) (g j))

def cert (μ : Law X) (x g : X → J → ℝ) (j : J) (e : E) :=
  μ.avg fun k => I.edge v (x k) (g k) j e

def Proper : Prop := ∀ j, v j (I.lo j) < v j (I.hi j)

omit [Fintype E] [DecidableEq E] in
theorem response {x g q : J → ℝ} {δ : ℝ} (hI : I.Proper v)
    (hg : ∀ j, |g j| ≤ 1) (hδ : 0 ≤ δ)
    (choice : ∀ j, (x j = v j (I.lo j) ∧ q j ≤ 0) ∨
      (x j = v j (I.hi j) ∧ 0 ≤ q j) ∨ |q j| ≤ δ) :
    ∑ j, I.par v x g j * q j ≤ Fintype.card J * δ := by
  simpa using sum_le_sum (s := univ) fun j _ => inner_axis (hI j) (hg j) hδ (choice j)

omit [Fintype J] in
theorem cert_mass (μ : Law X) (x g : X → J → ℝ) (hI : I.Proper v)
    (hg : ∀ k j, |g k j| ≤ 1) (j : J) : ∑ e, |I.cert v μ x g j e| ≤ 1 := by
  refine (sum_le_sum (fun e _ => μ.abs_le (fun k => I.edge v (x k) (g k) j e))).trans ?_
  rw [← Law.sum]
  apply μ.le
  intro k
  exact (weightOne_norm _ _ _ _).trans (split_bounds (hI j) (hg k j)).2.2.1

omit [Fintype J] [Fintype E] in
theorem cert_sign (μ : Law X) (x g : X → J → ℝ) (hI : I.Proper v) (j : J) :
    I.cert v μ x g j (I.lo j) ≤ 0 ∧ 0 ≤ I.cert v μ x g j (I.hi j) ∧
    ∀ e, e ≠ I.lo j → e ≠ I.hi j → I.cert v μ x g j e = 0 := by
  have hne : I.lo j ≠ I.hi j := fun h => (hI j).ne (congrArg (v j) h)
  refine ⟨μ.le (fun k => ?_), μ.ge (fun k => ?_), ?_⟩
  · simp [edge, weightOne, hne, leftPart]; split <;> simp
  · simp [edge, weightOne, hne.symm, rightPart]; split <;> simp
  · intro e h₁ h₂
    simp [cert, edge, weightOne, h₁, h₂]

omit [Fintype J] [Fintype E] in
theorem cert_cube (μ : Law X) (x f : X → J → ℝ) (hf : ∀ k, InCube (f k))
    (hv : ∀ j e, v j e ∈ Set.Icc (0:ℝ) 1) (hI : I.Proper v)
    (j : J) (e : E) (h : v j e = 0 ∨ v j e = 1) :
    I.cert v μ x (fun k j => f k j - x k j) j e = 0 := by
  unfold cert
  have hz : ∀ k, I.edge v (x k) (fun i => f k i - x k i) j e = 0 := by
    intro k
    have hne : I.lo j ≠ I.hi j := fun eq => (hI j).ne (congrArg (v j) eq)
    have ha := hI j
    have hl := (hv j (I.lo j)).1
    have hu := (hv j (I.hi j)).2
    have hf' := hf k j
    unfold edge weightOne leftPart rightPart
    simp only [min_def, max_def]
    rcases h with h | h <;> split_ifs <;> subst_vars <;> first | contradiction | linarith [hf'.1, hf'.2]
  simp [hz]

theorem edge_identity (x g : J → ℝ) (F : J → ℝ → ℝ) :
    pairing (I.edge v x g) (fun j e => F j (v j e)) =
    (∑ j, g j * F j (x j)) - ∑ j, I.par v x g j * F j (x j) := by
  rw [pairing, ← sum_sub_distrib]
  refine sum_congr rfl fun j _ => ?_
  unfold edge
  rw [weightOne_pair]
  simp only [par, tangent, leftPart, rightPart]
  split_ifs with hl hr hr
  · rw [← hl, ← hr]; ring
  · rw [← hl]; ring
  · rw [← hr]; ring
  · ring

theorem cert_identity (μ : Law X) (x g : X → J → ℝ) (F : J → ℝ → ℝ) :
    pairing (I.cert v μ x g) (fun j e => F j (v j e)) =
      μ.avg (fun k => ∑ j, g k j * F j (x k j)) -
      μ.avg (fun k => ∑ j, I.par v (x k) (g k) j * F j (x k j)) := by
  rw [← Law.sub]
  simp_rw [← I.edge_identity v, pairing, cert, Law.sum, Law.right]

/-- The inner conclusion for one field F. The same law may be tested at every missing y. -/
theorem boundary (μ : Law X) (x g : X → J → ℝ) (F Q : J → ℝ → ℝ)
    {ζ M : ℝ} (hI : I.Proper v) (hg : ∀ k j, |g k j| ≤ 1)
    (hζ : (Fintype.card J + 2 : ℝ) * ζ ≤ M)
    (hMinty : ∀ k, 8 * M ≤ ∑ j, g k j * F j (x k j))
    (hQ : ∀ k j, |F j (x k j) - Q j (x k j)| ≤ ζ)
    (hgame : μ.avg (fun k => ∑ j, I.par v (x k) (g k) j * Q j (x k j)) ≤ 2 * ζ) :
    7 * M ≤ pairing (I.cert v μ x g) (fun j e => F j (v j e)) := by
  rw [cert_identity]
  have hpar : μ.avg (fun k => ∑ j, I.par v (x k) (g k) j * F j (x k j)) -
      μ.avg (fun k => ∑ j, I.par v (x k) (g k) j * Q j (x k j)) ≤ Fintype.card J * ζ := by
    rw [← Law.sub]
    apply μ.le
    intro k
    rw [← sum_sub_distrib]
    refine (sum_le_sum (g := fun _ => ζ) (fun j _ => ?_)).trans_eq (by simp)
    rw [← mul_sub]
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (split_bounds (hI j) (hg k j)).2.2.2).trans (hQ k j)
  linarith [μ.ge hMinty]

end Cell
end FixedPoint
