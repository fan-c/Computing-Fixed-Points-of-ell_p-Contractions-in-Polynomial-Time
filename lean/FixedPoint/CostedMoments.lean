import FixedPoint.Scalar

/-! Cost of constructing every coefficient of the tangent objective,
including all signed log-moment denominators. -/
noncomputable section
open Finset
namespace FixedPoint.One.Counting
open Scalar

variable {A J : Type} [Fintype A] [Fintype J] (r : ℝ) (μ : Law A) (z : A → J → ℝ)

def moment (s : Sign J) (i : A) :=
  (((reg r).mul (reg (sgn s.2))).mul (reg (z i s.1))).exp

def mean (s : Sign J) := Scalar.sum univ fun i => (reg (μ.w i)).mul (moment r z s i)

def tangent := table fun i => Scalar.sum univ fun s : Sign J =>
  (moment r z s i).mul ((reg 1).div (mean r μ z s))

theorem tangent_eq : (tangent r μ z).val = tangentCost r μ z := by
  funext i
  simp only [tangent,table,Scalar.sum,mean,moment,reg,mul,div,Scalar.exp,one_div,
    tangentCost,M,Law.avg]

theorem tangent_ops : (tangent r μ z).ops =
    Fintype.card A * (Fintype.card (Sign J) * (6 + 5*Fintype.card A)) := by
  simp only [tangent,table,Scalar.sum,mean,moment,reg,mul,div,Scalar.exp,
    sum_const,card_univ,smul_eq_mul]
  ring

theorem tangent_budget {m : ℕ} (hm : Fintype.card A ≤ m) :
    (tangent r μ z).ops ≤ 64*Fintype.card J*m + 32*Fintype.card J*m*m := by
  rw [tangent_ops,Fintype.card_prod,Fintype.card_bool]
  calc
    _ ≤ m * (Fintype.card J * 2 * (6 + 5*m)) := by gcongr
    _ ≤ _ := by
      have h := Nat.zero_le (Fintype.card J * m)
      have h' := Nat.zero_le (Fintype.card J * m * m)
      nlinarith

end FixedPoint.One.Counting
