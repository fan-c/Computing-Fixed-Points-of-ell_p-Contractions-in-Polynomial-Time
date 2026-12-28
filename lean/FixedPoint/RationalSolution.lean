import FixedPoint.RationalBackend
import FixedPoint.RationalOptimum

noncomputable section
open Finset
namespace FixedPoint.RatGame
open One.Paper Arrays
variable {I A C R : Type}

theorem basis_rat (i : C) {v : ℝ} (hv : v ∈ Q) (j : C) : basis i v j ∈ Q := by
  unfold basis
  split <;> rational_data

theorem matrix_rat (B : EAH.Box I) (U : EAH.Rows I A) (b : exactBox B)
    (u : ∀ a, RationalRow U a) : RationalMatrix (matrix B U) := by
  have l (i) := (b i).1
  have h (i) := (b i).2
  have t (a) := (u a).1
  have g (a) := (u a).2
  rintro (⟨_|_,i⟩|a|a|⟨_|_,i⟩|i|(_|_)) <;> constructor
  all_goals try rintro (j|(_|z|j|j))
  all_goals simp only [matrix, pack, Sum.elim_inl,Sum.elim_inr,Pi.zero_apply]
  all_goals try apply basis_rat
  all_goals try apply Q.neg_mem
  all_goals first | apply l | apply h | apply t | apply g | rational_data

theorem call_rat {O : Arrays.Backend} (r : RationalLP O) [Fintype C] [Fintype R]
    (f : R → Assembly.Row C) (c : C → ℝ) {M : R → Constraint C}
    (e : (Assembly.assemble f c).val = (M,c)) (ok : ∃ x, optimal M c x)
    (m : RationalMatrix M) (v : ∀ i, c i ∈ Q) (i : C) : (O.call f c e ok).val i ∈ Q := by
  unfold Arrays.Backend.call
  apply r
  · rw [e];exact m
  · rw [e];exact v

theorem pair_law {O : Arrays.Backend} (r : RationalLP O) : PairLaw O.oracle := by
  intro I A _ _ B U h b u i
  apply Q.sub_mem
  all_goals
    dsimp only [Arrays.Backend.oracle,decode]
    exact call_rat r _ _ _ _ (matrix_rat B U b u) (fun _ => Q.zero_mem) _

end FixedPoint.RatGame

namespace FixedPoint.Review
open RatGame One.Paper

variable {J : Type} [Fintype J] [Nonempty J] [DecidableEq J]

/-- An ordinary LP solver using the real ellipsoid behind a rational interface. -/
def viaLP (O : Arrays.Backend) (u : Mode) (I : Instance J) :=
  run (fromSolver O.oracle.simplex) (bridge O.oracle) u I

theorem viaLP_spec (O : Arrays.Backend) (u : Mode) (I : Instance J)
    (o : RationalLP O) (p : I.p ∈ Q) (e : I.ε ∈ Q) (m : RationalMap u I) :
    let r := viaLP O u I
    InCube r.x ∧ (∀ j, r.x j ∈ Q) ∧ dp I.p (I.F r.x) r.x ≤ I.ε ∧ limits I r :=
  rational _ _ u I (bridge_rational (pair_law o)) p e m

/-- Fix an admissible LP solver once and for all. This is a mathematical
witness to the consistency of the interface, not an extraction of a solver. -/
def solution := viaLP (J := J) rational_solver.choose

theorem solution_spec (u : Mode) (I : Instance J)
    (p : I.p ∈ Q) (e : I.ε ∈ Q) (m : RationalMap u I) :
    let r := solution u I
    InCube r.x ∧ (∀ j, r.x j ∈ Q) ∧ dp I.p (I.F r.x) r.x ≤ I.ε ∧ limits I r :=
  viaLP_spec _ u I rational_solver.choose_spec p e m

theorem solution_grid (I : Instance J) (p : I.p ∈ Q) (e : I.ε ∈ Q) (g : Bool) :
    let r := solution (.grid g) I
    InCube r.x ∧ (∀ j, r.x j ∈ Q) ∧ dp I.p (I.F r.x) r.x ≤ I.ε ∧ limits I r :=
  solution_spec _ I p e (by intro c;cases c)

end FixedPoint.Review
