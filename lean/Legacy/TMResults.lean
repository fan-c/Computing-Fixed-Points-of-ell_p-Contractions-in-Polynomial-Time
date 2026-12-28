import Legacy.TMJob

noncomputable section
namespace FixedPoint.TM
open Bits
open Tariff RatGame
variable {J : Type} [Fintype J] [Nonempty J] [DecidableEq J]

namespace EndOne
open Bits.EndOne
open One One.Paper Tariff.Signed Tariff.Signed.Tape
variable (P : Input J) (L : BasicLP) (i r : ℕ) (snapInput : Bool)

def signedImage (he : Short i P.ε) : Image (job P L i r snapInput he) := by
  let a := job P L i r snapInput he
  have o : BasicSize (band P i r) := cramer_size (capacity P) (size P i) r
  exact translate a (singleEntry a.inputs) (signedPort o (Tape.rounded (Tariff.Signed.fits P) snapInput))

theorem signedReplay (he : Short i P.ε) (c : ℕ) :
    let z := path P L snapInput
    let a := job P L i r snapInput he
    InCube z.x ∧ One.dist₁ (P.F z.x) z.x ≤ P.ε ∧
    (∀ j, Short (Signed.spanBits P) (z.x j)) ∧
    z.q ≤ rounds P*perRound P ∧ z.n*(plan P).K ≤ rounds P*(plan P).K ∧
    (plan P).bits ≤ (capacity P).H ∧
    a.certified c ∧ runsWithin a c ∧ (signedImage P L i r snapInput he).Executes c := by
  obtain ⟨u,v,w,x,y,z,g⟩ := headline P L i r snapInput he c
  have d := (Tariff.Signed.fits P).axes
  exact ⟨u,v,w,x,y,z,g,Job.tapeTime _ _,Image.checked _ (by omega) _⟩

end EndOne

namespace EndFinite
open Bits.EndFinite
open Tariff.Finite Tariff.Finite.Machine
variable (P : Problem J) (O : Engine) (i r : ℕ) (copy : Bool)

def finiteImage (hp : Short i P.p) (he : Short i P.ε)
    (h : Distribution (band P i r copy) O) : Image (job P O i r copy hp he h) := by
  let a := job P O i r copy hp he h
  have g : Meets (band P i r copy) (Queries (input P copy) copy) := queries_ok (reply P copy)
  exact translate a (pairEntry a.inputs) (gamePort h (request_ok h g) (gamePort h g (mapPort (reply P copy))))

theorem finiteReplay (hp : Short i P.p) (he : Short i P.ε)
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
    a.certified c ∧ runsWithin a c ∧ (finiteImage P O i r copy hp he h).Executes c := by
  obtain ⟨u,v,w,x,y,z,g,p,q,a⟩ := headline P O i r copy hp he h c
  have d := (Tariff.Finite.fits (input P copy)).d
  exact ⟨u,v,w,x,y,z,g,p,q,a,Job.tapeTime _ _,Image.checked _ (by omega) _⟩

end EndFinite
end FixedPoint.TM
