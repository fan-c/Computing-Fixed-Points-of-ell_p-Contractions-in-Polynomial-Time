import FixedPoint.RationalClosure
import FixedPoint.RationalOracle
import FixedPoint.Algorithm

noncomputable section
open Finset Real
namespace FixedPoint.Review

open One.Paper RatGame
variable {J : Type} [Fintype J] [Nonempty J] [DecidableEq J]

inductive Mode where
  | exact
  | grid (snapInput : Bool)

def signedFeed (P : One.Input J) : Mode → Feed P
  | .exact => One.Paper.exact P
  | .grid u => (device P u).feed

def gameData (P : Problem J) : Mode → Data J
  | .exact => precise P
  | .grid u => rounded P u

structure Answer (J : Type) where
  x : J → ℝ
  queries : ℕ
  programs : ℕ
  columns : ℕ
  rows : ℕ

variable (L : BasicLP) (E : Engine) (u : Mode) (I : Instance J)

def run : Answer J :=
  if h : I.p = 1 then
    let P := I.signed h
    let z := One.Paper.solve L (signedFeed P u)
    ⟨z.x,z.q,z.n*(plan P).K,One.poolLimit (Fintype.card J),Fintype.card J+1⟩
  else
    let P := gameData (I.finite h) u
    let z := Design.run P E
    let a := Drive.sizes z.log
    ⟨z.val.val,a.queries,a.programs,Drive.cols (Design.scale P),Drive.rows (Design.scale P)⟩

def limits (r : Answer J) : Prop :=
  if h : I.p = 1 then
    let P := I.signed h
    (∀ j, r.x j ∈ Q) ∧ r.queries ≤ rounds P*perRound P ∧
      r.programs ≤ rounds P*(plan P).K ∧ r.columns = 2*Fintype.card J*(Fintype.card J+1) ∧
      r.rows = Fintype.card J+1
  else
    let P := I.finite h
    (r.queries:ℝ) ≤ P.bound 742 ∧ (r.programs:ℝ) ≤ P.bound 744 ∧
      (r.columns:ℝ) ≤ P.bound 368 ∧ (r.rows:ℝ) ≤ P.bound 369

omit [DecidableEq J] in
theorem original (P : Problem J) : (gameData P u).toProblem = P := by
  cases u <;> rfl

theorem verified :
    let r := run L E u I
    InCube r.x ∧ dp I.p (I.F r.x) r.x ≤ I.ε ∧ limits I r := by
  unfold run limits
  by_cases h : I.p = 1
  · simp only [dif_pos h]
    obtain ⟨hx,hq,hr,_,hl,hc,_⟩ := One.Paper.headline L (signedFeed (I.signed h) u)
    refine ⟨hx,?_,hq,hc,hl,rfl,trivial⟩
    have e (x y : J → ℝ) : dp I.p x y = One.dist₁ x y := by rw [h,One.dp_one]
    rw [e]
    exact hr
  · simp only [dif_neg h]
    have g := Design.headline (gameData (I.finite h) u) E
    cases u <;> obtain ⟨hx,hr,q,l,_,m,n⟩ := g <;> exact ⟨hx,hr,q,l,m,n⟩

def fromLP (O : Arrays.Backend) :=
  run (fromSolver O.oracle.simplex) (RatGame.reference O.oracle) u I

theorem fromLP_spec (O : Arrays.Backend) :
    let r := fromLP u I O
    InCube r.x ∧ dp I.p (I.F r.x) r.x ≤ I.ε ∧ limits I r :=
  verified _ _ u I


/-- Exact mode requires a map preserving rational points. In grid mode
there is no arithmetic hypothesis about the unknown map's values. -/
def RationalMap := u = Mode.exact →
  ∀ x, InCube x → (∀ j, x j ∈ Q) → ∀ j, I.F x j ∈ Q

theorem rational (o : E.rational) (p : I.p ∈ Q) (e : I.ε ∈ Q)
    (f : RationalMap u I) :
    let r := run L E u I
    InCube r.x ∧ (∀ j, r.x j ∈ Q) ∧ dp I.p (I.F r.x) r.x ≤ I.ε ∧ limits I r := by
  obtain ⟨hx,hr,hl⟩ := verified L E u I
  refine ⟨hx,?_,hr,hl⟩
  unfold run
  split
  · next h => exact (One.Paper.headline L (signedFeed (I.signed h) u)).2.1
  · next h =>
    have d : RationalData (gameData (I.finite h) u) := by
      cases u with
      | exact => exact ⟨p,e,f rfl⟩
      | grid g => exact rounded_data _ p e g
    exact rational_output d o

theorem rational_grid (o : E.rational) (p : I.p ∈ Q) (e : I.ε ∈ Q) (g : Bool) :
    let r := run L E (.grid g) I
    InCube r.x ∧ (∀ j, r.x j ∈ Q) ∧ dp I.p (I.F r.x) r.x ≤ I.ε ∧ limits I r :=
  rational L E _ I o p e (by intro c;cases c)

end FixedPoint.Review
