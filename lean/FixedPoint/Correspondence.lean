import FixedPoint.DraftPartition
import FixedPoint.DraftFeature

/-! The current partition inequality and an obstruction to identifying
the historical windowed feature map with the local map of the ℓ_p draft. -/
noncomputable section
namespace FixedPoint.Draft

variable {J : Type} {b : State J} {j : J} {p : Profile}

/-- Every subinterval of consecutive breakpoints satisfies the draft's
weighted error bound. Duplicate marks and further subdivisions are harmless. -/
theorem partition (h : p.Models b j) {a z m ρ r t : ℝ}
    (ha : 0 ≤ a) (hz : z ≤ 1) (az : a ≤ z) (hm : m ∈ Set.Icc (0:ℝ) 1)
    (ht : 0 < t) (hp : 0 < ρ) (hr : 0 < r)
    (quantiles : ∀ i : ℕ, ∀ u : (i:ℝ)*ρ ≤ 1,
      ¬(a < (h.quantile (i*ρ) (by positivity) u).val ∧
        (h.quantile (i*ρ) (by positivity) u).val < z))
    (median : ¬(a < m ∧ m < z))
    (right : ∀ k ≤ layers t ρ, ¬(a < m+t*(1+ρ)^k ∧ m+t*(1+ρ)^k < z))
    (left : ∀ k ≤ layers t ρ, ¬(a < m-t*(1+ρ)^k ∧ m-t*(1+ρ)^k < z)) :
    (z ≤ m ∨ m ≤ a) ∧
      (b.cdf j z-b.cdf j a) * max ((z-a)^r-t^r) 0 ≤ ρ^(r+1)*(max (a-m) (m-z))^r := by
  have hw := h.mass_le hp ha hz quantiles
  by_cases e : m ≤ a
  · refine ⟨.inr e,?_⟩
    obtain ⟨hm₀,hm₁⟩ := hm
    · rw [max_eq_left (show m-z ≤ a-m by linarith),show z-a = (z-m)-(a-m) by ring]
      apply coarse_error (x := a-m) (y := z-m) (by linarith) (by linarith) ht hp hr hw (by linarith)
      intro k hk bad
      exact right k hk ⟨by linarith [bad.1],by linarith [bad.2]⟩

  · obtain ⟨hm₀,hm₁⟩ := hm
    have e' : z ≤ m := le_of_not_gt (fun f => median ⟨lt_of_not_ge e,f⟩)
    refine ⟨.inl e',?_⟩
    rw [max_eq_right (show a-m ≤ m-z by linarith),show z-a = (m-a)-(m-z) by ring]
    apply coarse_error (x := m-z) (y := m-a) (by linarith) (by linarith) ht hp hr hw (by linarith)
    intro k hk bad
    exact left k hk ⟨by linarith [bad.2],by linarith [bad.1]⟩

/-- On any tile whose right end is below one, an outside value can
still be in the old enlarged window. The actual readout there is zero,
strictly below the lower bound for every convex mixture of the draft
features. This rules out a lossless change of coordinates on that tile. -/
theorem window_obstruction {c h B : ℝ} (lo : 0 ≤ c-h) (hi : c+h < 1) (hh : 0 < h)
    (hb : 2 ≤ B) (r : ℝ) (n : ℕ) :
    ∃ v ∈ Set.Icc (0:ℝ) 1, c+h < v ∧
      ∀ x : ℝ, (Phi B r c h v n).eval n x < (v-(c+h))^r/2 := by
  let v := min (c+2*h) 1
  have gt : c+h < v := lt_min (by linarith) hi
  have hw : |v-c| ≤ B*h := by
    rw [abs_of_nonneg (by linarith)]
    nlinarith [show v ≤ c+2*h from min_le_left _ _]
  refine ⟨v,⟨by linarith,min_le_right _ _⟩,gt,?_⟩
  intro x
  have pos := Real.rpow_pos_of_pos (sub_pos.mpr gt) r
  simpa [Phi,hw,zeroBlock,Block.eval] using half_pos pos

/-- On the draft side the bound on individual coefficients survives
every simplex read, so it also holds after interpolation. -/
theorem read_lower {t d : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1)
    (n : ℕ) (u : ℕ → ℝ) (hu : ∀ i, i ≤ n → d ≤ u i) : d ≤ read t n u := by
  obtain ⟨a,b,e⟩ := simplex ht n
  have h := Finset.sum_le_sum (s := Finset.range n) fun i hi =>
    mul_le_mul_of_nonneg_left (hu i (Finset.mem_range.mp hi).le) (a i)
  have z := add_le_add h (mul_le_mul_of_nonneg_left (hu n le_rfl) b)
  rw [← Finset.sum_mul,← add_mul,e,one_mul] at z
  exact z

end FixedPoint.Draft
