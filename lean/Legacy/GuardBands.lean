import FixedPoint.BandUpdate

/-! Inward rounding of the physical reward interval. A sub-cell
interval can collapse to zero mass. No smoothness or density bound is
needed to conclude the geometric statements below. -/
noncomputable section
namespace FixedPoint.One.Bands

theorem guard (m : ℕ) [NeZero m] {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    x ≤ left m x ∧ left m x < x+1/(m:ℝ) ∧
    y-1/(m:ℝ) < right m x y ∧ right m x y < y+1/(m:ℝ) ∧
    (left m x = right m x y ∨ right m x y ≤ y) := by
  have hm : 0 < (m:ℝ) := by exact_mod_cast NeZero.pos m
  have ly : 0 ≤ y := hx.trans hxy
  have down : x ≤ left m x := by
    rw [left,le_div_iff₀ hm,mul_comm]
    exact Nat.le_ceil _
  have up : left m x < x+1/(m:ℝ) := by
    rw [left,div_lt_iff₀ hm,add_mul,one_div,inv_mul_cancel₀ hm.ne',mul_comm x]
    exact Nat.ceil_lt_add_one (mul_nonneg hm.le hx)
  let v := (⌊(m:ℝ)*y⌋₊:ℝ)/m
  have v₀ : y-1/(m:ℝ) < v := by
    unfold v
    rw [lt_div_iff₀ hm,sub_mul,one_div,inv_mul_cancel₀ hm.ne',mul_comm y]
    linarith [Nat.lt_floor_add_one ((m:ℝ)*y)]
  have v₁ : v ≤ y := by
    unfold v
    rw [div_le_iff₀ hm,mul_comm y]
    exact Nat.floor_le (mul_nonneg hm.le ly)
  have v₂ : right m x y = max (left m x) v := by
    unfold right left v
    rw [Nat.cast_max]
    rcases le_total (⌈(m:ℝ)*x⌉₊:ℝ) (⌊(m:ℝ)*y⌋₊:ℝ) with h|h
    · rw [max_eq_right h,max_eq_right (div_le_div_of_nonneg_right h hm.le)]
    · rw [max_eq_left h,max_eq_left (div_le_div_of_nonneg_right h hm.le)]
  rw [v₂]
  refine ⟨down,up,v₀.trans_le (le_max_right _ _),max_lt (by linarith)
    (v₁.trans_lt (lt_add_of_pos_right _ (by positivity))),?_⟩
  rcases le_total v (left m x) with h|h
  · exact Or.inl (max_eq_left h).symm
  · exact Or.inr (max_le (h.trans v₁) v₁)

theorem guard_interior (m : ℕ) [NeZero m] {x y v : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y)
    (l : x+1/(m:ℝ) ≤ v) (r : v ≤ y-1/(m:ℝ)) :
    left m x < v ∧ v < right m x y :=
  ⟨(guard m hx hxy).2.1.trans_le l, r.trans_lt (guard m hx hxy).2.2.1⟩

end FixedPoint.One.Bands
