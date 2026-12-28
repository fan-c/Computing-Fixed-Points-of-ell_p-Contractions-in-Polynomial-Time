import Mathlib.Algebra.Order.Group.PosPart
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.ToLin
import Duality.FarkasBartl

/-! Vendored from `madvorak/duality` @ 99e264c (Apache-2.0) and ported to Lean 4.24.0 and
Mathlib f897ebc; only `equalityFarkas` is kept. See `Duality/VENDORED.md`. -/



/- Let's move from linear maps to matrices, which give more familiar
(albeit less general) formulations of the theorems of alternative. -/

variable {I J F : Type*} [Fintype I] [Fintype J] [Field F] [LinearOrder F] [IsStrictOrderedRing F]

open scoped Matrix

omit [LinearOrder F] [IsStrictOrderedRing F] in
/-- Local copy of `dotProduct_eq` (Mathlib.LinearAlgebra.Matrix.DotProduct), added in the port. -/
private lemma dotProduct_eq {n : Type*} [Fintype n] (v w : n → F) (h : ∀ u, v ⬝ᵥ u = w ⬝ᵥ u) :
    v = w := by
  classical
  funext i
  simpa [dotProduct_single] using h (Pi.single i 1)

local macro "finishit" : tactic => `(tactic| -- should be `private macro` which Lean does not allow
  unfold Matrix.mulVec Matrix.vecMul dotProduct <;>
  simp_rw [Finset.sum_mul] <;> rw [Finset.sum_comm] <;>
  congr <;> ext <;> congr <;> ext <;> ring)

/-- A system of linear equalities over nonnegative variables has a solution if and only if
we cannot obtain a contradiction by taking a linear combination of the inequalities. -/
theorem equalityFarkas (A : Matrix I J F) (b : I → F) :
    (∃ x : J → F, 0 ≤ x ∧ A *ᵥ x = b) ≠ (∃ y : I → F, 0 ≤ Aᵀ *ᵥ y ∧ b ⬝ᵥ y < 0) := by
  convert
    coordinateFarkasBartl Aᵀ.mulVecLin ⟨⟨(b ⬝ᵥ ·), dotProduct_add b⟩, (dotProduct_smul · b)⟩
      using 3
  · constructor <;> intro ⟨hx, hAx⟩ <;> refine ⟨hx, ?_⟩
    · intro
      simp
      rw [←hAx]
      finishit
    · simp at hAx
      apply dotProduct_eq
      intro w
      rw [←hAx w]
      finishit

