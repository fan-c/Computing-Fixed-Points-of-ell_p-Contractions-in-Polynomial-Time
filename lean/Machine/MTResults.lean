import Machine.MTLowering
import Machine.NumSigned
import Machine.FnComplete

namespace FixedPoint.Binary

open Online Online.Proof RatGame Selection


/-- The signed controller on four binary tapes. Only the map and
rational basic-optimum contracts are service assumptions. -/
theorem signedOracle :
    ∃ k₀, ∀ k, k₀ ≤ k → ∃ (M : Machine) (c d : ℕ),
      ∀ (x : Input) [NeZero x.d] (P : One.Input (Fin x.d)),
      x.p = 1 → (x.eps:ℝ) = P.ε →
      ∀ (S : Type) (o : Service S), MapLaw P.F o → BasicLaw o → ∀ b,
      ∃ y, Certified k c d M x o b y ∧ y.length = x.d ∧ InCube (Check.vector x.d y) ∧
        One.dist₁ (P.F (Check.vector x.d y)) (Check.vector x.d y) ≤ P.ε := by
  obtain ⟨i,go⟩ := signedComplete
  refine ⟨i,fun k hk => ?_⟩
  obtain ⟨M,c,d,h⟩ := implementation k
  refine ⟨M,c,d,?_⟩
  intro x _ P hp he S o a t b
  obtain ⟨sim,lim,y,e,ms,z⟩ := go k hk x P hp he S o a t b
  exact ⟨y,h x S o b y sim lim e ms,z⟩

/-- For each fixed exponent v, represented by the rational field of
the input. The machine and its exponents precede all varying inputs.
The two game sessions and rounded map are external services. -/
theorem finiteOracle (v : ℚ) (level : ℕ) :
    ∃ k₀, ∀ k, k₀ ≤ k → ∃ (M : Machine) (c d : ℕ),
      ∀ (x : Input) [NeZero x.d] (P : Problem (Fin x.d)),
      x.p = v → (x.p:ℝ) = P.p → (x.eps:ℝ) = P.ε →
      let X := rounded P x.snap
      let ord := orders X
      ∀ (S : Type) (o : Service S), MapLaw P.F₀ o →
      Games.Backend (configured k x o) P level ord → ∀ b,
      ∃ y, Certified k c d M x o b y ∧ y.length = x.d ∧ InCube (Check.vector x.d y) ∧
        dp P.p (P.F₀ (Check.vector x.d y)) (Check.vector x.d y) ≤ P.ε := by
  obtain ⟨i,go⟩ := finiteComplete v level
  refine ⟨i,fun k hk => ?_⟩
  obtain ⟨M,c,d,h⟩ := implementation k
  refine ⟨M,c,d,?_⟩
  intro x _ P hv hp he X ord S o a t b
  obtain ⟨sim,lim,y,e,ms,z⟩ := go k hk x P (hp.symm.trans (congrArg Rat.cast hv)) hp he S o a t b
  exact ⟨y,h x S o b y sim lim e ms,z⟩

end FixedPoint.Binary
