import Machine.SimIndependent

/-! The remaining register obligations precede the quantifier over
services. They are stated on fragments where no exchange is possible.
The witness is an invariant of the original online machine. -/
namespace FixedPoint.Online.Proof

theorem signedMeasured (level : ℕ) :
    ∃ k₀, ∀ k, k₀ ≤ k → ∀ (x : Input) [NeZero x.d] (P : One.Input (Fin x.d)),
      x.p = 1 → (x.eps:ℝ) = P.ε →
      Walk.RowMath (Isolate.lab k x) P → Walk.DensityMath (Isolate.lab k x) P →
      ∀ (S : Type) (o : Service S), MapLaw P.F o → BasicLaw o → ∀ b,
      let N := ceiling x k
      let z := run x k o b
      Nonempty (Simulation N N x o b) ∧ z.1.past.length ≤ (totalCost k).eval (inputSize x) ∧
      ∃ y, z.2 = .answer y ∧ Charge.Measured x k z.1 y ∧
        y.length = x.d ∧ InCube (Check.vector x.d y) ∧
        One.dist₁ (P.F (Check.vector x.d y)) (Check.vector x.d y) ≤ P.ε := by
  obtain ⟨i,bound⟩ := Init.Params.enough
  obtain ⟨j,cap⟩ := ScaleUp.signed level
  refine ⟨max i j,?_⟩
  intro k hk x _ P hp he rows density S o maps law b
  let p := configured k x o
  have u := (cap x P he).trans (larger ((le_max_right i j).trans hk))
  have size : Walk.Fits (p:=p) P level := ⟨u,u⟩
  have reserve := (bound x P he).trans (larger ((le_max_left i j).trans hk))
  let sim := Walk.signedSimulation (p:=p) (P:=P) hp he size rfl reserve maps law
    (Isolate.rows p P rows) (Isolate.axes p P density) b
  obtain ⟨y,r⟩ := reaches (x:=x) (k:=k) maps.trueMap sim
  obtain ⟨cost,_,res⟩ := signedOnline (x:=x) P hp he maps.trueMap k b
  refine ⟨⟨sim⟩,?_,y,r,Charge.measured (x:=x) maps.trueMap r,res y r⟩
  rw [total_eq,← polynomial]
  exact cost.2.2.1

theorem finiteMeasured (v : ℝ) (level : ℕ) :
    ∃ k₀, ∀ k, k₀ ≤ k → ∀ (x : Input) [NeZero x.d] (P : Problem (Fin x.d)),
      P.p = v → (x.p:ℝ) = P.p → (x.eps:ℝ) = P.ε →
      ∀ ord : Games.Orders (RatGame.rounded P x.snap),
      Games.LocalGame (Isolate.lab k x) P level ord →
      ∀ (S : Type) (o : Service S), MapLaw P.F₀ o →
      Games.Backend (configured k x o) P level ord → ∀ b,
      let N := ceiling x k
      let z := run x k o b
      Nonempty (Simulation N N x o b) ∧ z.1.past.length ≤ (totalCost k).eval (inputSize x) ∧
      ∃ y, z.2 = .answer y ∧ Charge.Measured x k z.1 y ∧
        y.length = x.d ∧ InCube (Check.vector x.d y) ∧
        dp P.p (P.F₀ (Check.vector x.d y)) (Check.vector x.d y) ≤ P.ε := by
  obtain ⟨j,cap⟩ := ScaleUp.finite v level
  refine ⟨j,?_⟩
  intro k hk x _ P hv hp he ord parts S o maps backend b
  let p := configured k x o
  have u := (cap x P hv he).trans (larger hk)
  have size : Games.Fits p P level := ⟨u,u⟩
  let sim := Games.simulationFinite (p:=p) (P:=P) hp he maps size backend
    (Isolate.game p P parts) b
  obtain ⟨y,r⟩ := reaches (x:=x) (k:=k) maps.trueMap sim
  obtain ⟨cost,_,res⟩ := finiteOnline (x:=x) P hp he maps.trueMap k b
  refine ⟨⟨sim⟩,?_,y,r,Charge.measured (x:=x) maps.trueMap r,res y r⟩
  rw [total_eq,← polynomial]
  exact cost.2.2.1

end FixedPoint.Online.Proof
