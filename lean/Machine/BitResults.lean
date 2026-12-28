import Machine.BitTape

noncomputable section
namespace FixedPoint.Bits
open Tariff RatGame
variable {J : Type} [Fintype J] [Nonempty J] [DecidableEq J]

namespace EndOne
open One One.Paper Tariff.Signed Tariff.Signed.Tape
variable (P : Input J) (L : BasicLP) (i r : ℕ) (snapInput : Bool)

theorem signedTime (he : Short i P.ε) (c : ℕ) :
    let z := path P L snapInput
    let a := job P L i r snapInput he
    InCube z.x ∧ One.dist₁ (P.F z.x) z.x ≤ P.ε ∧
    (∀ j, Short (Signed.spanBits P) (z.x j)) ∧
    z.q ≤ rounds P*perRound P ∧ z.n*(plan P).K ≤ rounds P*(plan P).K ∧
    (plan P).bits ≤ (capacity P).H ∧
    a.certified c ∧ runsWithin a c := by
  obtain ⟨u,v,w,x,y,z,g⟩ := headline P L i r snapInput he c
  exact ⟨u,v,w,x,y,z,g,Job.tapeTime _ _⟩

end EndOne

namespace EndFinite
open Tariff.Finite Tariff.Finite.Machine
variable (P : Problem J) (O : Engine) (i r : ℕ) (copy : Bool)

theorem finiteTime (hp : Short i P.p) (he : Short i P.ε)
    (h : Distribution (band P i r copy) O) (c : ℕ) :
    let F := input P copy
    let z := path P O copy
    let l := Drive.sizes z.log
    let a := job P O i r copy hp he h
    InCube z.val.val ∧ dp P.p (P.F₀ z.val.val) z.val.val ≤ P.ε ∧
    (l.queries:ℝ) ≤ F.bound 742 ∧ (l.programs:ℝ) ≤ F.bound 744 ∧
    l.fits (Drive.cols (Design.scale F)) (Drive.rows (Design.scale F)) ∧
    (Drive.cols (Design.scale F):ℝ) ≤ F.bound 368 ∧
    (Drive.rows (Design.scale F):ℝ) ≤ F.bound 369 ∧
    F.bits ≤ (capacity F).H ∧ ((capacity F).H:ℝ) ≤ F.bound 401 ∧
    a.certified c ∧ runsWithin a c := by
  obtain ⟨u,v,w,x,y,z,g,p,q,a⟩ := headline P O i r copy hp he h c
  exact ⟨u,v,w,x,y,z,g,p,q,a,Job.tapeTime _ _⟩

end EndFinite
end FixedPoint.Bits
