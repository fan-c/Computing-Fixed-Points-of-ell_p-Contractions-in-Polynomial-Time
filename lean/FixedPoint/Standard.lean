import FixedPoint.Start
import FixedPoint.Counting

/-! The constants in the central cut subroutine and their instantiation for
the fixed point problem. The geometric and LP interfaces defined here
are instantiated in Geometry and BoxDuality. -/
noncomputable section
open Finset
namespace FixedPoint
namespace EAH

def radius (n : ℕ) := 3 * Real.sqrt n
def calls (n : ℕ) (ζ : ℝ) := cutBudget n (radius n) (tolerance n ζ)

theorem radius_exact (n : ℕ) : (radius n)^2 = 9*(n:ℝ) := by
  rw [radius,mul_pow,Real.sq_sqrt (Nat.cast_nonneg _)]
  norm_num

theorem ratio (n : ℕ) (ζ : ℝ) :
    radius n / tolerance n ζ = 12 * (n:ℝ)*Real.sqrt n / ζ := by
  rw [radius,tolerance,div_div_eq_mul_div];ring

def Geometry (ζ : ℝ) : Prop :=
  ∀ (I : Type) [Fintype I] [Nonempty I], ∃ S : Type,
    Nonempty (Central I S (tolerance (Fintype.card I) ζ) (radius (Fintype.card I)))

def ExactLP : Prop :=
  ∀ (I : Type) [Fintype I] [Nonempty I] (P : Box I),
    (∀ i, P.lo i ≤ P.hi i) → (∀ i, -2 ≤ P.lo i ∧ P.hi i ≤ 2) →
    ∀ n : ℕ, 0 < n → ∀ U : Rows I (Fin n), Nonempty (LP P U)

theorem backend {ζ : ℝ} (hζ : 0 < ζ) (hz : ζ ≤ 1)
    (geometry : Geometry ζ) (solver : ExactLP) : Backend ζ := by
  intro I _ _
  obtain ⟨S,⟨C⟩⟩ := geometry I
  have hd : 1 ≤ (Fintype.card I:ℝ) := by exact_mod_cast Fintype.card_pos
  have hd' : 0 < (Fintype.card I:ℝ) := by linarith
  refine ⟨⟨S,tolerance (Fintype.card I) ζ, radius (Fintype.card I), ?_, ?_,
    (radius_exact _).symm.le, ?_, (gap_exact Fintype.card_pos ζ).le, C,
    fun P h b => solver I P h b _ (Nat.zero_lt_succ _)⟩⟩
  · unfold tolerance; positivity
  · rw [tolerance,div_le_iff₀ (by positivity)]
    linarith
  · unfold radius; positivity

end EAH
open EAH
variable {J : Type} [Fintype J] [Nonempty J] [DecidableEq J]

omit [DecidableEq J] in
theorem Problem.zeta_lt_one (P : Problem J) : P.ζ < 1 := by
  have hd : 1 ≤ (Fintype.card J:ℝ) := by exact_mod_cast Fintype.card_pos
  have hr : (P.ε/8)^P.p ≤ (1:ℝ) := Real.rpow_le_one
    (by linarith [P.hε]) (by linarith [P.hε1]) (by linarith [P.hp])
  rw [Problem.ζ,Problem.M,M₀,div_lt_iff₀ (by linarith)]
  linarith [mul_le_one₀ P.gamma_bound (Real.rpow_nonneg (by linarith [P.hε]) _) hr]

/-- Main reduction. The output is a query of the normalized inner response
procedure, and the residual is measured on the original map. -/
theorem standard_run (P : Problem J) (geometry : Geometry P.ζ) (solver : ExactLP)
    (partition : ∀ b : State J, Nonempty (Prepared P b)) :
    ∃ t ≤ P.budget, ∃ x, Path P P.start t x ∧ InCube x ∧ dp P.p (P.F₀ x) x ≤ P.ε :=
  adaptive_run P (backend P.zeta_pos P.zeta_lt_one.le geometry solver) partition

end FixedPoint
