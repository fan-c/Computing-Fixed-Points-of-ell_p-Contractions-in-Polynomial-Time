import FixedPoint.Storage
import FixedPoint.OneWeights

/-! A common statement about the output for all finite p ≥ 1. The stronger
algorithm-specific statements are scheduled and One.Evaluator.costed. -/
noncomputable section
namespace FixedPoint

theorem approximate {J : Type} [Fintype J] [Nonempty J] (p ε : ℝ)
    (hp : 1 ≤ p) (hε : 0 < ε) (hu : ε ≤ 1) (F : (J → ℝ) → J → ℝ)
    (cube : ∀ x, InCube x → InCube (F x))
    (lip : ∀ x y, InCube x → InCube y → dp p (F x) (F y) ≤ dp p x y) :
    ∃ x, InCube x ∧ dp p (F x) x ≤ ε := by
  classical
  rcases hp.eq_or_lt with h|h
  · subst p
    simp_rw [One.dp_one] at lip ⊢
    let P : One.Input J := ⟨F,ε,hε,hu,cube,lip⟩
    obtain ⟨_,_,x,_,_,hx,e⟩ := P.solve
    exact ⟨x,hx,e⟩
  · let P : Problem J := ⟨p,h,ε,hε,hu,F,cube,lip⟩
    obtain ⟨_,_,x,_,hx,e,_⟩ := scheduled P
    exact ⟨x,hx,e⟩

end FixedPoint
