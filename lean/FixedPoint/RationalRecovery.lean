import FixedPoint.RationalBasis
import FixedPoint.RationalContract

noncomputable section
open Finset
namespace FixedPoint.RatGame
open One.Paper EAH

/-- A rational LP oracle only needs to preserve the dual balance right-hand
sides in the joint primal-dual feasibility system. -/
def PairLaw (O : Oracle) : Prop :=
  ∀ {I A : Type} [Fintype I] [Fintype A] (B : Box I) (U : Rows I A) (h),
    (∀ i, B.lo i ∈ Q ∧ B.hi i ∈ Q) → (∀ a, RationalRow U a) →
    ∀ i, (O.pair B U h).plus i - (O.pair B U h).minus i ∈ Q

variable {I A M H : Type} [Fintype I] {B : Box I} {O : Oracle}

theorem recovered_masses [Fintype A] [Nonempty A] {U : Rows I A} (o : PairLaw O)
    (b : ∀ i, B.lo i ∈ Q ∧ B.hi i ∈ Q) (u : ∀ a, RationalRow U a)
    (valid : ∀ i, B.lo i ≤ B.hi i) (a : A) :
    (O.recover B U valid).μ.w a ∈ Q := by
  let z := O.recover B U valid
  refine basic_rational z.μ U.g z.basic (fun i j => (u i).2 j) ?_ a
  intro j
  rw [z.balance]
  apply o B U _ b u

variable [Nonempty I] [DecidableEq I]
  {U : Rows I M} {η ν R : ℝ} {q l f c d m : ℕ}

theorem fill_masses (o : PairLaw O)
    (b : ∀ i, B.lo i ∈ Q ∧ B.hi i ∈ Q) (u : ∀ a, RationalRow U a)
    (hv : 0 < ν) (hr : 0 < R) (valid : ∀ i, B.lo i ≤ B.hi i)
    (hd : Fintype.card I ≤ d) (hm : cutBudget (Fintype.card I) R ν ≤ m)
    (box : ∀ i, -2 ≤ B.lo i ∧ B.hi i ≤ 2) (hv1 : ν ≤ 1)
    (rad : 9*(Fintype.card I:ℝ) ≤ R^2) (gap : 2*Fintype.card I*ν ≤ η/2)
    (z : Forward.Tape hv hr B U η (cutBudget (Fintype.card I) R ν)) (a) :
    (Forward.fill hv hr valid hd hm O box hv1 rad gap z).val.μ.w a ∈ Q := by
  letI : NeZero (cutBudget (Fintype.card I) R ν) := ⟨Nat.succ_ne_zero _⟩
  unfold Forward.fill
  dsimp only [Paid.map,Paid.resize,Paid.recover]
  apply recovered_masses o b
  intro i
  apply u

theorem solve_masses (o : PairLaw O)
    (b : ∀ i, B.lo i ∈ Q ∧ B.hi i ∈ Q) (u : ∀ a, RationalRow U a)
    (e : Level) (valid : ∀ i, B.lo i ≤ B.hi i)
    (ger : Forward.Answer q l f c d m B U η H)
    (hd : Fintype.card I ≤ d) (hm : calls (Fintype.card I) η ≤ m)
    (hη : 0 < η) (hi : η ≤ 1) (box : ∀ i, -2 ≤ B.lo i ∧ B.hi i ≤ 2) :
    Sum.elim (fun _ => True) (fun t => ∀ i, t.μ.w i ∈ Q)
      (Forward.solve e valid ger hd hm O hη hi box).val := by
  unfold Forward.solve
  dsimp only [Paid.thenLP,Paid.bind]
  generalize (Forward.run _ _ e valid ger (calls (Fintype.card I) η)).val = z
  rcases z with ((x|⟨r,k,v⟩)|t)
  · trivial
  · have red {α : Type} {p r : Prop} (f : p → r → α) (h : p ∧ r) :
        @And.rec p r (fun _ => α) f h = f h.1 h.2 := by cases h;rfl
    dsimp only [Paid.free]
    simp only [red,Sum.elim_inr]
    intro i
    split <;> rational_data
  · dsimp only [Paid.map,Sum.elim_inr]
    intro i
    exact fill_masses o b u _ _ _ _ _ _ _ _ _ _ i

end FixedPoint.RatGame
