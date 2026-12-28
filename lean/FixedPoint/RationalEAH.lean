import FixedPoint.RationalMinty

noncomputable section
open Finset Real
namespace FixedPoint.RatGame

open EAH
variable {I M : Type} [Fintype I]

/-- Recovery needs only a distribution with support at most dimension plus two
and an upper bound on expected payoff on the whole product box. -/
structure Certificate (B : Box I) (U : Rows I M) (η : ℝ) (N : ℕ) where
  ms : Fin N → M
  μ : Law (Fin N)
  sparse : Fintype.card μ.Support ≤ Fintype.card I + 2
  bound : ∀ x, B.inside x → μ.avg (fun i => U.u (ms i) x) ≤ 2*η

/-- A uniform game interface, independent of fixed points. The half allowance
η is passed to the reference primitive. The supported law may use all 2η.
The argument must answer with a nonpositive row even at a tie. -/
structure Engine where
  play : ∀ {I M H : Type} [Fintype I] [Nonempty I] [DecidableEq I]
    {B : Box I} {U : Rows I M} {η : ℝ} {q l f c d m : ℕ}
    (e : Level), (∀ i, B.lo i ≤ B.hi i) → Forward.Answer q l f c d m B U 0 H →
    Fintype.card I ≤ d → calls (Fintype.card I) η ≤ m → 0 < η → η ≤ 1 →
    (∀ i, -2 ≤ B.lo i ∧ B.hi i ≤ 2) →
    Paid (calls (Fintype.card I) η*q)
      (calls (Fintype.card I) η*l+(1+calls (Fintype.card I) η))
      (calls (Fintype.card I) η*(f+e.inner)) (calls (Fintype.card I) η*(c+e.outer)) d m
      (H ⊕ Certificate B U η (calls (Fintype.card I) η))

/-- An instance from the already verified exact-real ellipsoid, with its actual LP
ledger. An implementation returning rational centers and sparse masses can use
the same public interface. -/
def reference (O : EAH.Oracle) : Engine where
  play := by
    intro I M H _ _ _ B U η q l f c d m e valid ger hd hm hη hi box
    let rows : Forward.Answer q l f c d m B U η H := fun x hx =>
      (ger x hx).map (Sum.map id fun u => ⟨u.val,u.property.trans hη.le⟩)
    let z := Forward.solve e valid rows hd hm O hη hi box
    exact z.map (Sum.map id fun u => ⟨u.ms,u.μ,u.sparse.trans (Nat.le_succ _),
      fun x hx => u.recovered.bound hη.le ⟨x,hx⟩⟩)

end FixedPoint.RatGame
