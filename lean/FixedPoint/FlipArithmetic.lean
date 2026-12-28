import FixedPoint.Scalar
import FixedPoint.Bang

/-! A full eligibility table for the deterministic sign scan.
The bound even allows recomputing each unit vector for every projection. -/
noncomputable section
open Finset
namespace FixedPoint.Bang.ScanCost
open Scalar
variable {H L : Type} [Fintype H] [Fintype L]

def norm (x : H → ℝ) : Scalar ℝ :=
  let t := Scalar.sum univ fun h => (reg (x h)).mul (reg (x h))
  ⟨Real.sqrt t.val,t.ops+1⟩

def unit (x : H → ℝ) (h : H) := (reg (x h)).div (norm x)

variable (T : ℝ) (ξ : L → H → ℝ) (χ : L → Bool)

def weight (h : H) :=
  ((reg 3).mul (reg T)).add
    (Scalar.sum univ fun e => (reg (sign (χ e))).mul (unit (ξ e) h))

def projection (e : L) :=
  Scalar.sum univ fun h => (weight T ξ χ h).mul (unit (ξ e) h)

def eligible (e : L) : Scalar Bool :=
  let a := norm (ξ e)
  let b := (projection T ξ χ e).abs
  ⟨decide (0 < a.val ∧ b.val ≤ 2/3),a.ops+b.ops+3⟩

def flags := table (eligible T ξ χ)

theorem test (e : L) : (flags T ξ χ).val e = true ↔ Eligible T ξ χ e := by
  simp only [flags,table,eligible,projection,weight,Scalar.sum,unit,norm,Scalar.abs,
    add,reg,mul,div,decide_eq_true_eq,Eligible,proj,W,unitVec,norm₂,pow_two]

def size (h l : ℕ) :=
  let r := h*2+1
  let u := r+1
  let w := 1+l*(u+1+1)+1
  l*(r+(h*(w+u+1+1)+1)+3)

theorem counted : (flags T ξ χ).ops = size (Fintype.card H) (Fintype.card L) := by
  simp only [flags,table,eligible,projection,weight,Scalar.sum,unit,norm,Scalar.abs,
    add,reg,mul,div,sum_const,card_univ,smul_eq_mul,size,zero_add]

theorem bound {a : ℕ} (ha : 1 ≤ a) (hh : Fintype.card H ≤ a) (hl : Fintype.card L ≤ a) :
    (flags T ξ χ).ops ≤ 32*a^4 := by
  rw [counted]
  refine le_trans (b := size a a) ?_ ?_
  · simp only [size]
    gcongr
  · have p : a ≤ a^2 := by nlinarith
    have q : a^2 ≤ a^3 := pow_le_pow_right₀ ha (by decide)
    have r : a^3 ≤ a^4 := pow_le_pow_right₀ ha (by decide)
    unfold size
    nlinarith

end FixedPoint.Bang.ScanCost
