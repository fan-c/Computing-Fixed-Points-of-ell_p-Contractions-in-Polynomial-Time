import Machine.RSAdapter
import Machine.MTServices

noncomputable section
namespace FixedPoint.Binary
open Finset
open Online Online.Proof ServiceBridge PolyOracle.LP

/-- Both endpoints use the original controller, with the same two empty
session registers. The map has only a precision and a list of rationals. -/
theorem signedLP :
    ∃ k₀, ∀ k, k₀ ≤ k → ∃ (M : Machine) (c d : ℕ),
      ∀ (x : Input) [NeZero x.d] (P : One.Input (Fin x.d)),
      x.p = 1 → (x.eps:ℝ) = P.ε →
      ∀ (L : Solver) (q : Query), Rounds P.F q →
      ∃ y, Certified k c d M x (service L q) origin y ∧ y.length = x.d ∧
        InCube (Check.vector x.d y) ∧
        One.dist₁ (P.F (Check.vector x.d y)) (Check.vector x.d y) ≤ P.ε := by
  obtain ⟨k₀,ok⟩ := signedOracle
  refine ⟨k₀,fun k h => ?_⟩
  obtain ⟨M,c,d,a⟩ := ok k h
  exact ⟨M,c,d,fun x _ P hp he L q hq =>
    a x P hp he _ (service L q) (maps L q hq) (basics L q) origin⟩

/-- The exponent is fixed before choosing the machine and cutoff.
No EAH, completion, real arithmetic or trace hypothesis is used. -/
theorem finiteLP (v : ℚ) :
    ∃ k₀, ∀ k, k₀ ≤ k → ∃ (M : Machine) (c d : ℕ),
      ∀ (x : Input) [NeZero x.d] (P : Problem (Fin x.d)),
      x.p = v → (x.p:ℝ) = P.p → (x.eps:ℝ) = P.ε →
      ∀ (L : Solver) (q : Query), Rounds P.F₀ q →
      ∃ y, Certified k c d M x (service L q) origin y ∧ y.length = x.d ∧
        InCube (Check.vector x.d y) ∧
        dp P.p (P.F₀ (Check.vector x.d y)) (Check.vector x.d y) ≤ P.ε := by
  obtain ⟨k₀,ok⟩ := finiteOracle v 0
  refine ⟨k₀,fun k h => ?_⟩
  obtain ⟨M,c,d,a⟩ := ok k h
  exact ⟨M,c,d,fun x _ P hv hp he L q hq =>
    a x P hv hp he _ (service L q) (maps L q hq) (backend L q k x P 0 _) origin⟩

end FixedPoint.Binary
