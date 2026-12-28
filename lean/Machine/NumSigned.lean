import Machine.NumDensity

namespace FixedPoint.Online.Proof

/-- Uniform, service-only completion of the actual signed controller.
The chosen exponent is independent of the input and all service replies. -/
theorem signedComplete :
    ∃ k₀, ∀ k, k₀ ≤ k → ∀ (x : Input) [NeZero x.d] (P : One.Input (Fin x.d)),
      x.p = 1 → (x.eps:ℝ) = P.ε →
      ∀ (S : Type) (o : Service S), MapLaw P.F o → BasicLaw o → ∀ b,
      let N := ceiling x k
      let z := run x k o b
      Nonempty (Simulation N N x o b) ∧ z.1.past.length ≤ (totalCost k).eval (inputSize x) ∧
      ∃ y, z.2 = .answer y ∧ Charge.Measured x k z.1 y ∧
        y.length = x.d ∧ InCube (Check.vector x.d y) ∧
        One.dist₁ (P.F (Check.vector x.d y)) (Check.vector x.d y) ≤ P.ε := by
  obtain ⟨i,go⟩ := signedMeasured 0
  obtain ⟨j,cap⟩ := ScaleUp.signed 0
  refine ⟨max i j,?_⟩
  intro k hk x _ P hp he
  have bound := (cap x P he).trans (larger ((le_max_right i j).trans hk))
  have size : Walk.Fits (p:=Isolate.lab k x) P 0 := ⟨bound,bound⟩
  exact go k ((le_max_left i j).trans hk) x P hp he
    (Walk.rowMath size he) (Walk.densityMath size he)

end FixedPoint.Online.Proof
