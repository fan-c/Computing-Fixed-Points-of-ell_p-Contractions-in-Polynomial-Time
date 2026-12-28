import FixedPoint.CoarseArithmetic
import FixedPoint.SignedRound

/-! Shared coarse endpoint array, a minimum over the stored payoffs,
and assembly of the selected coarse row. -/
noncomputable section
open Finset
namespace FixedPoint
open Features EAH
namespace Scalar
variable {J A E : Type} [Fintype J] [Fintype A] [Fintype E] {P : Problem J}
  {a : Atoms J A} {w : J → Law A} (g : Grid P a w E)

def endpoints (q : ∀ l, g.Guess l) :=
  table fun l => table fun j => table fun e =>
    let tile := g.C j e
    (((reg (g.v j e)).sub (reg tile.c)).div (reg tile.h)).bind
      (poly ((q l).val j e) g.S)

theorem endpoints_eq (q : ∀ l, g.Guess l) :
    (endpoints g q).val = fun l => g.read (q l).val := by
  funext l j e
  simp only [endpoints,table,Scalar.bind,reg,sub,div,poly_eq]
  rfl

theorem endpoints_ops (q : ∀ l, g.Guess l) :
    (endpoints g q).ops ≤ Fintype.card (Hyp J) *
      (Fintype.card J * (Fintype.card E * (2+polyOps g.S))) := by
  apply table_ops
  intro l
  apply table_ops
  intro j
  apply table_ops
  intro e
  exact Nat.add_le_add_left (poly_ops _ _ _) 2

def payoffs (c : J → E → ℝ) (z : Hyp J → J → E → ℝ) :=
  table fun l =>
    let p := Scalar.sum univ fun j =>
      Scalar.sum univ fun e => (reg (c j e)).mul (reg (z l j e))
    p.add ((reg g.margin).mul (penalty c g.α))

theorem payoffs_eq (c : J → E → ℝ) (z : Hyp J → J → E → ℝ) :
    (payoffs g c z).val = fun l => pairing c (z l) + g.margin * D c g.α := rfl

theorem payoffs_ops (c : J → E → ℝ) (z : Hyp J → J → E → ℝ) :
    (payoffs g c z).ops = Fintype.card (Hyp J) *
      (5*(Fintype.card J * Fintype.card E) + 2*Fintype.card J+2) := by
  simp only [payoffs,table,Scalar.sum,reg,add,mul,penalty_ops,sum_const,card_univ,smul_eq_mul]
  ring

end Scalar


namespace Scan
variable {A : Type} [Fintype A] [Nonempty A]

def minimum (v : A → ℝ) : Scalar A := by
  let a := (univ : Finset A).toList
  have h : a ≠ [] := by simp [a,Finset.univ_nonempty.ne_empty]
  exact ⟨One.Machine.scan v (a.head h) a,a.length⟩

theorem minimum_spec (v : A → ℝ) :
    (∀ i, v (minimum v).val ≤ v i) ∧ (minimum v).ops = Fintype.card A := by
  unfold minimum
  dsimp only
  exact ⟨fun i => (One.Machine.scan_spec v _ _).2 i (by simp),by simp⟩

end Scan

namespace Frame
variable {J E C A : Type} [Fintype J] [Nonempty J] [Fintype E] [DecidableEq E]
  [Fintype C] [DecidableEq C] [Fintype A] [DecidableEq J]
  {P : Problem J} {a : Atoms J A} {w : J → Law A} {g : Grid P a w E}
  (f : Frame g C) (K : Kit (FineKeys J g.S) P.ζ)

def measured : Rows (CoarseKeys J C g.S) (f.Move K) where
  c m := (f.rows K).c m
  g m := (Scalar.slopes f.labels.tag m.2.val.c (normal g) m.1 g.S).val
  bounded m i := by
    rw [Scalar.slopes_eq]
    exact (f.rows K).bounded m i

theorem measured_eq : f.measured K = f.rows K := by
  unfold measured
  simp only [Scalar.slopes_eq]
  rfl

end Frame
end FixedPoint
