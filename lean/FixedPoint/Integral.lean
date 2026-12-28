import FixedPoint.Median

/-! Exact integration of a piecewise constant density. A split changes
neither the CDF nor the integral of any enlarged interval. -/
noncomputable section
open Finset
namespace FixedPoint
variable {J : Type} {b t u : State J}

def Subdivision.trans (s : Subdivision b t) (r : Subdivision t u) : Subdivision b u where
  up j i := s.up j (r.up j i)
  left j i := (s.left j _).trans (r.left j i)
  right j i := (r.right j i).trans (s.right j _)
  equal j f := (s.equal j f).trans (r.equal j _)

namespace State
def separates (b : State J) (j : J) (x : ℝ) :=
  ∀ i, x ≤ b.lo j i ∨ b.hi j i ≤ x

def cdf (b : State J) (j : J) (x : ℝ) := ∑ i, b.leftMass j i x

theorem preserved (s : Subdivision b t) {j : J} {x : ℝ} (h : b.separates j x) :
    t.separates j x := by
  intro i
  exact (h (s.up j i)).imp (fun g => g.trans (s.left j i)) (fun g => (s.right j i).trans g)

variable (b) (x : J → ℝ) (j : J)
theorem split_separates : (b.splitAt x).separates j (x j) := by
  refine b.each_child ?_ ?_
  · intro i
    rw [(b.pieces j i x).1,(b.pieces j i x).2.1]
    rcases le_total (x j) (b.lo j i) with h|h
    · exact Or.inl h
    · exact Or.inr (max_le h (min_le_left _ _))
  · intro i
    rw [(b.pieces j i x).2.2.1,(b.pieces j i x).2.2.2]
    rcases le_total (b.hi j i) (x j) with h|h
    · exact Or.inr h
    · exact Or.inl (le_max_of_le_right (le_min le_rfl h))

theorem density (i : Fin b.N) :
    ∃ q, (b.w j).w i = q*(b.hi j i-b.lo j i) := by
  rcases (b.range j i).2.1.eq_or_lt with he|he
  · exact ⟨0,by rw [zero_mul,b.zero j i he]⟩
  · exact ⟨_,(div_mul_cancel₀ _ (sub_pos.mpr he).ne').symm⟩

theorem left_integral (i : Fin b.N) {q : ℝ} (eq : (b.w j).w i = q*(b.hi j i-b.lo j i))
    (a : ℝ) : b.leftMass j i a =
      q*(max (b.lo j i) (min a (b.hi j i))-b.lo j i) := by
  change (b.w j).w i*((max (b.lo j i) (min a (b.hi j i))-b.lo j i)/(b.hi j i-b.lo j i)) = _
  rw [eq]
  rcases (b.range j i).2.1.eq_or_lt with h|h
  · rw [h,max_eq_left (min_le_right _ _)];simp
  · rw [mul_assoc,mul_div_cancel₀ _ (sub_pos.mpr h).ne']

theorem split_cdf (a : ℝ) : (b.splitAt x).cdf j a = b.cdf j a := by
  unfold cdf
  erw [sum_pairs (n := b.N)]
  apply sum_congr rfl
  intro i _
  obtain ⟨q,hq⟩ := b.density j i
  let t := b.splitAt x
  obtain ⟨hl,hm,hn,hr⟩ := b.pieces j i x
  have e : b.leftMass j i (x j) = q*((b.m j).middle (x j) i - b.lo j i) :=
    b.left_integral j i hq _
  have f : (t.w j).w (pair i 0) = q*(t.hi j (pair i 0)-t.lo j (pair i 0)) := by
    dsimp only [t];rw [hl,hm];exact (b.cutL j i x).trans e
  have g : (t.w j).w (pair i 1) = q*(t.hi j (pair i 1)-t.lo j (pair i 1)) := by
    dsimp only [t];rw [hr,hn]
    apply (b.cutR j i x).trans
    rw [rightMass,hq,e];ring
  rw [b.left_integral j i hq]
  change t.leftMass j (pair i 0) a + t.leftMass j (pair i 1) a = _
  rw [t.left_integral j _ f,t.left_integral j _ g]
  unfold t
  rw [hl,hm,hn,hr]
  have lb : b.lo j i ≤ (b.m j).middle (x j) i := ((b.m j).bounds _ _).1
  have ub : (b.m j).middle (x j) i ≤ b.hi j i := ((b.m j).bounds _ _).2
  rcases le_total a ((b.m j).middle (x j) i) with h|h
  · rw [min_eq_left h, min_eq_left (h.trans ub),max_eq_left h];ring
  · rw [min_eq_right h,max_eq_right lb,max_eq_right (le_min h ub),
      max_eq_right (lb.trans (le_min h ub))];ring

theorem integrate (a : ℝ) (h : b.separates j a) :
    b.cdf j a = (b.w j).avg (fun i => flag (b.center.u j i ≤ a)) := by
  apply sum_congr rfl
  intro i _
  dsimp only
  rcases (b.range j i).2.1.eq_or_lt with e|e
  · simp [leftMass,b.zero j i e]
  rcases h i with hi|hi
  · have hm : (b.m j).middle a i = b.lo j i := max_eq_left ((min_le_left _ _).trans hi)
    rw [(b.divide j i _).2.2.1 hm,flag_no (by dsimp [center];linarith : ¬b.center.u j i ≤ a),mul_zero]
  · have hm : (b.m j).middle a i = b.hi j i := by
      change max (b.lo j i) (min a (b.hi j i)) = _
      rw [min_eq_right hi,max_eq_right e.le]
    rw [flag_yes ((b.centered j i).2.trans hi),mul_one]
    exact (sub_eq_zero.mp ((b.divide j i _).2.2.2 hm)).symm

theorem interval (l r : ℝ) (hl : b.separates j l) (hr : b.separates j r) (le : l ≤ r) :
    (b.w j).avg (fun i => flag (l ≤ b.center.u j i ∧ b.center.u j i ≤ r)) =
      b.cdf j r - b.cdf j l := by
  rw [b.integrate j _ hr,b.integrate j _ hl,←Law.sub]
  apply sum_congr rfl
  intro i _
  by_cases hw : (b.w j).w i = 0
  · simp [hw]
  have e := (b.range j i).2.1.lt_of_ne (fun h => hw (b.zero j i h))
  have ne : b.center.u j i ≠ l := by
    dsimp [center];rcases hl i with h|h <;> linarith
  rcases lt_or_gt_of_ne ne with h|h
  · simp [flag,not_le.mpr h,h.le,h.le.trans le]
  · simp [flag,not_le.mpr h,h.le]

end State
end FixedPoint
