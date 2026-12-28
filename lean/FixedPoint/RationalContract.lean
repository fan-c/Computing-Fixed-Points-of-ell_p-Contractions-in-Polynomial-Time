import FixedPoint.RationalDensity

noncomputable section
open Finset Real
namespace FixedPoint.RatGame

open One.Paper EAH

variable {I M H : Type} [Fintype I]

def RationalRow (U : Rows I M) (a : M) := U.c a ∈ Q ∧ ∀ i, U.g a i ∈ Q

def Pass {B : Box I} {U : Rows I M} {η : ℝ} {n : ℕ}
    (success : H → Prop) (good : M → Prop) (z : H ⊕ Certificate B U η n) :=
  Sum.elim success (fun r => (∀ i, r.μ.w i ∈ Q) ∧ ∀ i, good (r.ms i)) z

/-- Interface law for a rational implementation. For rational input boxes
and payoffs the engine only calls the supplied response at rational centers.
Successful values and stored rows must come from these responses. Any unused
padding repeats a returned row. No property of fixed points is mentioned. -/
def Engine.rational (O : Engine) : Prop :=
  ∀ {I M H : Type} [Fintype I] [Nonempty I] [DecidableEq I]
    {B : Box I} {U : Rows I M} {η : ℝ} {q l f c d m : ℕ}
    (e : Level) (valid : ∀ i, B.lo i ≤ B.hi i) (ger : Forward.Answer q l f c d m B U 0 H)
    (hd : Fintype.card I ≤ d) (hm : calls (Fintype.card I) η ≤ m)
    (hη : 0 < η) (hi : η ≤ 1) (box : ∀ i, -2 ≤ B.lo i ∧ B.hi i ≤ 2)
    (success : H → Prop) (good : M → Prop),
    η ∈ Q → (∀ i, B.lo i ∈ Q ∧ B.hi i ∈ Q) →
    (∀ x hx, (∀ i, x i ∈ Q) →
      Sum.elim success (fun a => good a.val ∧ RationalRow U a.val) (ger x hx).val) →
    Pass success good (O.play e valid ger hd hm hη hi box).val

variable {J : Type} [Fintype J] {P : Data J}

def hit (x : Success P) := ∀ j, x.val j ∈ Q

structure RationalData (P : Data J) : Prop where
  p : P.p ∈ Q
  ε : P.ε ∈ Q
  reply : ∀ x, InCube x → (∀ j, x j ∈ Q) → ∀ j, P.O x j ∈ Q

theorem RationalData.fee (a : RationalData P) : P.fee ∈ Q := by
  have h := (exact_input P a.p a.ε).2.2.1
  unfold Data.fee;rational_data

theorem RationalData.residual (a : RationalData P) {x} (hx : InCube x)
    (h : ∀ j, x j ∈ Q) (j : J) : P.residual x j ∈ Q := by
  have g := (exact_input P a.p a.ε).1
  exact Q.sub_mem (Q.mul_mem (Q.sub_mem Q.one_mem g) (a.reply _ hx h j)) (h j)

theorem rounded_data [Nonempty J] (A : Problem J) (p : A.p ∈ Q) (e : A.ε ∈ Q) (input : Bool) :
    RationalData (rounded A input) where
  p := p
  ε := e
  reply x hx _ j := by
    obtain ⟨u,hu⟩ := grid_value A input hx j
    rw [hu];rational_data

end FixedPoint.RatGame
