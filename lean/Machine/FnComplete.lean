import Machine.FnLocal

namespace FixedPoint.Online.Proof
open RatGame Selection

/-- Fixed finite exponent. Only the map and the two rational game
service contracts remain. The controller generates its own requests. -/
theorem finiteComplete (v : ℝ) (level : ℕ) :
    ∃ k₀, ∀ k, k₀ ≤ k → ∀ (x : Input) [NeZero x.d] (P : Problem (Fin x.d)),
      P.p = v → (x.p:ℝ) = P.p → (x.eps:ℝ) = P.ε →
      let X := rounded P x.snap
      let ord := orders X
      ∀ (S : Type) (o : Service S), MapLaw P.F₀ o →
      Games.Backend (configured k x o) P level ord → ∀ b,
      let N := ceiling x k
      let z := run x k o b
      Nonempty (Simulation N N x o b) ∧ z.1.past.length ≤ (totalCost k).eval (inputSize x) ∧
      ∃ y, z.2 = .answer y ∧ Charge.Measured x k z.1 y ∧
        y.length = x.d ∧ InCube (Check.vector x.d y) ∧
        dp P.p (P.F₀ (Check.vector x.d y)) (Check.vector x.d y) ≤ P.ε := by
  obtain ⟨i,go⟩ := Selection.finiteOrdered v level
  obtain ⟨j,cap⟩ := ScaleUp.finite v level
  refine ⟨max i j,?_⟩
  intro k hk x _ P hv hp he
  have bound := (cap x P hv he).trans (larger ((le_max_right i j).trans hk))
  have size : Games.Fits (Isolate.lab k x) P level := ⟨bound,bound⟩
  exact go k ((le_max_left i j).trans hk) x P hv hp he
    (fun _ => Rational.localGame size hp he)

end FixedPoint.Online.Proof
