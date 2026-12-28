import FixedPoint.Simplex
import FixedPoint.Geometry

/-! A single feasibility LP for a matching primal and dual pair, followed by
one ordinary coordinate LP per padded row. None of these calls requires a
basic optimum from the supplied solver. -/
noncomputable section
open Finset
namespace FixedPoint.EAH

variable {I A : Type} [Fintype I] [Fintype A] {P : Box I} {U : Rows I A}

structure Pair (P : Box I) (U : Rows I A) where
  b : I → ℝ
  s : ℝ
  feasible : P.inside b
  rows : ∀ a, s ≤ U.u a b
  μ : Law A
  plus : I → ℝ
  minus : I → ℝ
  ppos : ∀ i, 0 ≤ plus i
  mpos : ∀ i, 0 ≤ minus i
  balance : ∀ i, μ.avg (fun a => U.g a i) = plus i - minus i
  strong : μ.avg U.c + ∑ i, (P.hi i * plus i - P.lo i * minus i) = s

/-- The combined system is affine, including the equality of objective
values. Its objective can be identically zero. -/
structure Oracle where
  pair : ∀ {I A : Type} [Fintype I] [Fintype A] (P : Box I) (U : Rows I A),
    Nonempty (Pair P U) → Pair P U
  simplex : Simplex.Solver

def exactOracle : Oracle := ⟨fun _ _ h => Classical.choice h,Simplex.exactSolver⟩

def Pair.thin (s : Simplex.Solver) (z : Pair P U) : LP P U := by
  let D : Simplex.Data A I := ⟨U.g,fun i => z.plus i - z.minus i,U.c,z.μ.avg U.c⟩
  let μ : {μ // D.valid μ} := ⟨z.μ,z.balance,le_rfl⟩
  let ν := Simplex.prune s D μ
  have b : ∀ i, ν.val.avg (fun a => U.g a i) = z.plus i - z.minus i := ν.property.1
  refine ⟨z.b,z.s,z.feasible,z.rows,ν.val,z.plus,z.minus,z.ppos,z.mpos,b,?_,
    Simplex.prune_basic s D μ⟩
  apply le_antisymm ((add_le_add ν.property.2 le_rfl).trans_eq z.strong)
  have h : z.s ≤ ν.val.avg (fun a => U.u a z.b) := ν.val.ge z.rows
  simp only [Rows.u,Law.add,Law.sum,Law.right,b] at h
  refine h.trans (add_le_add le_rfl (sum_le_sum fun i _ => ?_))
  linarith [mul_le_mul_of_nonneg_right (z.feasible i).1 (z.mpos i),
    mul_le_mul_of_nonneg_right (z.feasible i).2 (z.ppos i)]

def Oracle.recover (O : Oracle) (P : Box I) (U : Rows I A) [Nonempty A]
    (valid : ∀ i, P.lo i ≤ P.hi i) : LP P U := by
  have h : Nonempty (Pair P U) := by
    obtain ⟨z⟩ := strong_duality P U valid
    exact ⟨⟨z.b,z.s,z.feasible,z.rows,z.μ,z.plus,z.minus,z.ppos,z.mpos,z.balance,z.strong⟩⟩
  exact Pair.thin O.simplex (O.pair P U h)

def pairVariables (n m : ℕ) := 3*n + m + 1
def pairConstraints (n m : ℕ) := 5*n + 2*m + 2

theorem pair_dominates (n m : ℕ) :
    m ≤ pairVariables n m ∧ Simplex.rows m n ≤ pairConstraints n m := by
  unfold pairVariables pairConstraints Simplex.rows
  omega

end FixedPoint.EAH
