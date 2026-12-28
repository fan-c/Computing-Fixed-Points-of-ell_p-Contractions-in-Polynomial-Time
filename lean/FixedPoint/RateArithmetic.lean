import FixedPoint.Scalar
import FixedPoint.Storage

/-! Arithmetic of one reward at an arbitrary argument. Coefficients
are stored trial fields. The grid scales and label weights are shared. -/
noncomputable section
open Finset
namespace FixedPoint
namespace Scalar
variable {J E : Type} [Fintype J] [Fintype E]

def penalty (c α : J → E → ℝ) :=
  Scalar.sum univ fun j => Scalar.sum univ fun e =>
    ((reg (c j e)).abs).mul (reg (α j e))

theorem penalty_eq (c α : J → E → ℝ) : (penalty c α).val = D c α := rfl

theorem penalty_ops (c α : J → E → ℝ) :
    (penalty c α).ops = Fintype.card J * (Fintype.card E*3 + 1) := by
  simp only [penalty,Scalar.sum,reg,mul,Scalar.abs,sum_const,card_univ,smul_eq_mul]

/-- Terminal status is stored at the leaf. The test otherwise computes
a difference, absolute value, product and comparison. -/
def windowFlag (B : ℝ) (C : Tile) (x : ℝ) : Scalar ℝ := ⟨flag (C.W B x),4⟩

end Scalar
namespace Round
open Scalar
variable {J E A X B : Type} [Fintype J] [Fintype E] [Fintype A]
  [Fintype X] [Fintype B] [DecidableEq E]
  {P : Problem J} {a : Atoms J A} {w : J → Law A} {g : Grid P a w E}
  (r : Round g X B) (l : Hyp J) (j : J) (x : ℝ)

def scaleCost :=
  Scalar.sum univ fun i => (reg ((r.μ l).w i)).mul (penalty (r.boxes l i).c g.α)

def errors :=
  Scalar.sum univ fun e =>
    let avg := Scalar.sum univ fun i =>
      (reg ((r.μ l).w i)).mul ((reg ((r.boxes l i).c j e)).abs)
    let err := ((reg g.β).mul (reg (g.α j e))).mul (windowFlag g.B (g.C j e) x)
    avg.mul err

def blocked : Scalar ℝ :=
  ⟨flag ((j=l.1 ∧ side (g.m j) x ≠ l.2) ∨ ∃ i, ((r.boxes l i).fine j).W g.B x),
    4 + 5*Fintype.card B⟩

def reward :=
  (blocked r l j x).add ((errors r l j x).div
    ((reg P.M).add ((reg g.margin).mul (scaleCost r l))))

theorem reward_eq : (r.reward l j x).val = r.rate l j x := rfl

def rateCost (d e b : ℕ) := (4 + 5*b) + (e*((b*3 + 6 + 1)+1) + (b*(d*(e*3+1)+2)+2)+1)+1

theorem reward_ops : (r.reward l j x).ops =
    rateCost (Fintype.card J) (Fintype.card E) (Fintype.card B) := by
  simp only [reward,errors,scaleCost,blocked,reg,Scalar.sum,windowFlag,Scalar.abs,
    add,div,mul,penalty_ops,sum_const,card_univ,smul_eq_mul,rateCost]
  ring

theorem rate_mono {d e b d' e' b' : ℕ} (hd : d ≤ d') (he : e ≤ e') (hb : b ≤ b') :
    rateCost d e b ≤ rateCost d' e' b' := by
  unfold rateCost
  gcongr

theorem rate_bound {d e b a : ℕ} (ha : 1 ≤ a) (hd : d ≤ a) (he : e ≤ a) (hb : b ≤ a) :
    rateCost d e b + 3 ≤ 48*a^3 := by
  refine (Nat.add_le_add_right (rate_mono hd he hb) 3).trans ?_
  have h := Nat.mul_le_mul_right a ha
  have k : a^2 ≤ a^3 := pow_le_pow_right₀ ha (by decide)
  unfold rateCost
  nlinarith

end Round
end FixedPoint
