import FixedPoint.CostedMoments
import FixedPoint.Work

/-! One signed advance. The evaluation result for each pool entry is
bound once, outside the coordinate loop. The full-pool optimum and each reduction read the same table.
The transformed evaluator and LP calls are charged separately. -/
noncomputable section
open Finset
namespace FixedPoint
namespace Cost

def digits (b : ℕ) := 8*(b+1)
def rank (t : ℕ) := 32*(t+1)
def matrix (m n : ℕ) := 16*(m+1)*(n+1)
def point (d t b : ℕ) := 32 + d*(rank t + 2*digits b + 32)
def signed (d m : ℕ) := 64 + 64*d*m + 32*d*m*m
def finish (d t b : ℕ) := 64 + d*(32*(d+1) + 4*rank t + 2*digits b + 32)

end Cost
namespace One.Counting
open Scalar

variable {J : Type} [Fintype J] [DecidableEq J]
  {G : Map J} {h δ : ℝ} (o : Oracle G h δ) (T : ℝ) (c : Cloud J)

def moved (h : ℝ) (i : Sign J × c.A) :=
  table fun j => (reg (c.z i.2 j)).add ((reg h).mul (reg (dir i.1 j)))

def sample (i : Sign J × c.A) :=
  (moved (h := h) c i).bind fun z =>
    let y := o.eval z
    table fun j => ((reg T).mul (reg (y j))).sub (reg (z j))

def samples := table (sample o T c)

theorem samples_eq (i : Sign J × c.A) :
    (samples o T c).val i = residual o T (pool h c i) := rfl

theorem samples_ops : (samples o T c).ops =
    Fintype.card (Sign J × c.A) * (4*Fintype.card J) := by
  simp only [samples,sample,moved,Scalar.bind,table,reg,mul,add,sub,
    sum_const,card_univ,smul_eq_mul]
  ring

def means (v : Sign J × c.A → J → ℝ) :=
  table fun s => table fun j => Scalar.sum univ fun i =>
    (reg (c.μ.w i)).mul (reg (v (s,i) j))

omit [DecidableEq J] in
theorem means_ops (v : Sign J × c.A → J → ℝ) :
    (means c v).ops = Fintype.card (Sign J × c.A) * (2*Fintype.card J) := by
  simp only [means,table,Scalar.sum,reg,mul,sum_const,card_univ,smul_eq_mul,Fintype.card_prod]
  ring

def cap {A : Type} [Fintype A] (μ : Law A) (v : A → ℝ) :=
  Scalar.sum univ fun i => (reg (μ.w i)).mul (reg (v i))

theorem cap_ops {A : Type} [Fintype A] (μ : Law A) (v : A → ℝ) :
    (cap μ v).ops = 2 * Fintype.card A := by
  simp only [cap,Scalar.sum,reg,mul,sum_const,card_univ,smul_eq_mul]
  ring

def priorTable (r h : ℝ) :=
  table fun i => Scalar.sum univ fun s : Sign J =>
    (moment r (pool h c) s i).mul ((reg 1).div (mean r c.μ c.z s))

theorem prior_eq (r h : ℝ) : (priorTable c r h).val = prior r h c := by
  funext i
  simp only [priorTable,table,Scalar.sum,mean,moment,reg,mul,div,Scalar.exp,one_div,
    prior,M,Law.avg]

theorem prior_ops (r h : ℝ) : (priorTable c r h).ops =
    Fintype.card (Sign J × c.A) * (Fintype.card (Sign J) * (6 + 5*Fintype.card c.A)) := by
  simp only [priorTable,table,Scalar.sum,mean,moment,reg,mul,div,Scalar.exp,
    sum_const,card_univ,smul_eq_mul]
  ring

/-- Measure residuals, tangent objective and its optimum cap. Each of m
additional optimizations uses a support mask and an indicator vector.
There is room for final masks, time, temperature and control. -/
def advanceOps (r : ℝ) (μ : Law (Sign J × c.A)) :=
  let m := Fintype.card (Sign J × c.A)
  let v := samples o T c
  let pen := priorTable c r h
  32 + v.ops + pen.ops + ((cap μ pen.val).ops + 2*m*m + 4*m)

theorem advance_bound [Nonempty J] (r : ℝ) (μ : Law (Sign J × c.A))
    (hc : Fintype.card (Sign J × c.A) ≤ poolLimit (Fintype.card J)) :
    advanceOps o T c r μ ≤ Cost.signed (Fintype.card J) (poolLimit (Fintype.card J)) := by
  simp only [advanceOps,samples_ops,cap_ops,prior_ops]
  have eq : Fintype.card (Sign J) = Fintype.card J*2 := by
    rw [Fintype.card_prod,Fintype.card_bool]
  rw [eq]
  let m := poolLimit (Fintype.card J)
  let d := Fintype.card J
  have ha : Fintype.card c.A ≤ poolLimit (Fintype.card J) := by
    rw [Fintype.card_prod] at hc
    exact (Nat.le_mul_of_pos_left _ Fintype.card_pos).trans hc
  calc
    _ ≤ 32 + m*(4*d) + m*(d*2*(6+5*m)) + (2*m + 2*m*m + 4*m) := by
      unfold m d
      gcongr
    _ ≤ Cost.signed d m := by
      unfold Cost.signed
      by_cases hd : d = 0
      · have hm : m = 0 := by unfold m poolLimit;rw [show Fintype.card J = 0 from hd]
        rw [hd,hm];decide
      have h₁ := Nat.mul_le_mul_right m (show 1 ≤ d from Nat.one_le_iff_ne_zero.mpr hd)
      have h₂ := Nat.mul_le_mul_right m h₁
      nlinarith [Nat.zero_le (d*m),Nat.zero_le (d*m*m)]

end One.Counting
end FixedPoint
