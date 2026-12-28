import Machine.SimBounds

/-! Uniform cutoffs precede both the instance and the online interaction.
The numerical block lemmas are explicit hypotheses, separate from
service behavior. In particular there is no premise about the exit. -/
namespace FixedPoint.Online.Proof

variable {S : Type}
abbrev configured (k : ℕ) (x : Input) (o : Service S) : Env S :=
  ⟨ceiling x k,ceiling x k,x,o⟩

theorem larger {k l : ℕ} {x : Input} (h : k ≤ l) : ceiling x k ≤ ceiling x l :=
  Nat.pow_le_pow_right (by have := ScaleUp.large x;omega) (Nat.succ_le_succ h)

theorem signedUniform (level : ℕ) :
    ∃ k₀, ∀ k, k₀ ≤ k → ∀ (x : Input) [NeZero x.d] (P : One.Input (Fin x.d)),
      x.p = 1 → (x.eps:ℝ) = P.ε →
      ∀ (S : Type) (o : Service S), MapLaw P.F o → BasicLaw o →
      ∀ (R : Walk.Layout (configured k x o) P), Walk.LocalWalk R → Walk.LocalAxes R →
      ∀ b,
      let N := ceiling x k
      let z := run x k o b
      Nonempty (Simulation N N x o b) ∧ Costs N N x z.1 ∧
      z.1.past.length ≤ (totalCost k).eval (inputSize x) ∧
      ∃ y, z.2 = .answer y ∧ y.length = x.d ∧ InCube (Check.vector x.d y) ∧
        One.dist₁ (P.F (Check.vector x.d y)) (Check.vector x.d y) ≤ P.ε := by
  obtain ⟨j,cap⟩ := ScaleUp.signed level
  refine ⟨j,?_⟩
  intro k hk x _ P hp he S o map law R parts axes b
  have u := (cap x P he).trans (larger hk)
  have size : Walk.Fits (p:=configured k x o) P level := ⟨u,u⟩
  let sim := Walk.simulationOne parts axes law map size hp he b
  obtain ⟨y,returned⟩ := reaches (x:=x) (k:=k) map.trueMap sim
  obtain ⟨cost,_,res⟩ := signedOnline (x:=x) P hp he map.trueMap k b
  refine ⟨⟨sim⟩,cost,?_,y,returned,res y returned⟩
  rw [total_eq,← polynomial]
  exact cost.2.2.1

theorem finiteUniform (v : ℝ) (level : ℕ) :
    ∃ k₀, ∀ k, k₀ ≤ k → ∀ (x : Input) [NeZero x.d] (P : Problem (Fin x.d)),
      P.p = v → (x.p:ℝ) = P.p → (x.eps:ℝ) = P.ε →
      ∀ (S : Type) (o : Service S), MapLaw P.F₀ o →
      ∀ (ord : Games.Orders (RatGame.rounded P x.snap)),
      Games.Backend (configured k x o) P level ord →
      Games.LocalGame (configured k x o) P level ord →
      ∀ b,
      let N := ceiling x k
      let z := run x k o b
      Nonempty (Simulation N N x o b) ∧ Costs N N x z.1 ∧
      z.1.past.length ≤ (totalCost k).eval (inputSize x) ∧
      ∃ y, z.2 = .answer y ∧ y.length = x.d ∧ InCube (Check.vector x.d y) ∧
        dp P.p (P.F₀ (Check.vector x.d y)) (Check.vector x.d y) ≤ P.ε := by
  obtain ⟨j,cap⟩ := ScaleUp.finite v level
  refine ⟨j,?_⟩
  intro k hk x _ P hv hp he S o map ord backend parts b
  have u := (cap x P hv he).trans (larger hk)
  have size : Games.Fits (configured k x o) P level := ⟨u,u⟩
  let sim := Games.simulationFinite (p:=configured k x o) (P:=P) hp he map size backend parts b
  obtain ⟨y,returned⟩ := reaches (x:=x) (k:=k) map.trueMap sim
  obtain ⟨cost,_,res⟩ := finiteOnline (x:=x) P hp he map.trueMap k b
  refine ⟨⟨sim⟩,cost,?_,y,returned,res y returned⟩
  rw [total_eq,← polynomial]
  exact cost.2.2.1

end FixedPoint.Online.Proof
