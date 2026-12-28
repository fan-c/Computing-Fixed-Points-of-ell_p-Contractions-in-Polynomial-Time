import FixedPoint.Review

noncomputable section
open Finset Module Filter Topology
namespace FixedPoint.RatGame
open One.Paper

/-- For a finite set of nonnegative slacks there is a rational projection
whose reflection through the identity also preserves nonnegativity.
This is used to justify the rational LP interface, never as a solver. -/
theorem project_slack {R : Type} [Fintype R] (s : R → ℝ) (hs : ∀ r, 0 ≤ s r) :
    ∃ f : ℝ →ₗ[ℚ] ℝ, (∀ x, f x ∈ Q) ∧ f 1 = 1 ∧
      ∀ r, 0 ≤ f (s r) ∧ f (s r) ≤ 2 * s r := by
  classical
  let I := ↥(Basis.ofVectorSpaceIndex ℚ ℝ)
  let b : Basis I ℚ ℝ := Basis.ofVectorSpace ℚ ℝ
  let a : I → ℝ := fun i => b i
  let g : (I → ℝ) → ℝ →ₗ[ℚ] ℝ := fun y => b.constr ℚ y
  have id (x : ℝ) : g a x = x := by
    have h : g a = LinearMap.id := b.constr_self ℚ (LinearMap.id : ℝ →ₗ[ℚ] ℝ)
    rw [h];rfl
  have cg (x : ℝ) : Continuous (fun y => g y x) := by
    simp only [g,Basis.constr_apply,Finsupp.sum,Rat.smul_def]
    exact continuous_finset_sum _ fun i _ => continuous_const.mul (continuous_apply i)
  have near : ∀ᶠ y in 𝓝 a, 0 < g y 1 ∧
      ∀ r, 0 ≤ g y (s r) ∧ g y (s r) ≤ 2 * s r * g y 1 := by
    refine Filter.Eventually.and
      ((isOpen_lt continuous_const (cg 1)).mem_nhds (by change 0 < g a 1;rw [id];norm_num))
      (eventually_all.mpr ?_)
    intro r
    rcases (hs r).eq_or_lt with h|h
    · exact Eventually.of_forall fun y => by simp [← h]
    have l : ∀ᶠ y in 𝓝 a, 0 < g y (s r) :=
      (isOpen_lt continuous_const (cg _)).mem_nhds (by change 0 < g a _;rw [id];exact h)
    have u : ∀ᶠ y in 𝓝 a, g y (s r) < 2*s r*g y 1 :=
      (isOpen_lt (cg _) (continuous_const.mul (cg 1))).mem_nhds
        (by change g a _ < _ * g a 1;rw [id,id];linarith)
    exact (l.and u).mono fun _ h => ⟨h.1.le,h.2.le⟩
  obtain ⟨t,ht,ho,ha⟩ := mem_nhds_iff.mp near
  have dense : DenseRange (Pi.map (fun _ : I => (Rat.cast : ℚ → ℝ))) :=
    DenseRange.piMap fun _ => Rat.denseRange_cast
  obtain ⟨v,hv⟩ := dense.exists_mem_open ho ⟨a,ha⟩
  let y : I → ℝ := fun i => v i
  obtain ⟨d,k⟩ := ht hv
  have qr (x : ℝ) : g y x ∈ Q := by
    simp only [g,Basis.constr_apply,Finsupp.sum,Rat.smul_def,y]
    exact Q.sum_mem fun i _ => Q.mul_mem (by simp) (by simp)
  refine ⟨(g y 1)⁻¹ • g y,fun x => Q.mul_mem (Q.inv_mem (qr _)) (qr x),
    inv_mul_cancel₀ (show 0 < g y 1 from d).ne',fun r => ?_⟩
  change 0 < g y 1 at d
  have c : 0 ≤ g y (s r) ∧ g y (s r) ≤ 2*s r*g y 1 := k r
  change 0 ≤ (g y 1)⁻¹ * g y (s r) ∧ (g y 1)⁻¹ * g y (s r) ≤ 2*s r
  rw [← div_eq_inv_mul]
  exact ⟨div_nonneg c.1 d.le,(div_le_iff₀ d).mpr c.2⟩

end FixedPoint.RatGame
