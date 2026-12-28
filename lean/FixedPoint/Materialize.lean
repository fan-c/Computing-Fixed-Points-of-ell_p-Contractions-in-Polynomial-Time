import FixedPoint.SampleBudget

/-! Operation bounds for the weight arrays of a full pass. -/
noncomputable section
open Finset
namespace FixedPoint
namespace Store
open Scalar
variable {J : Type} [Fintype J] {P : Problem J} {b : State J} {t : ℕ} (a : Store P b t)

theorem values_ops [Nonempty J] (ht : t ≤ P.budget) (j : J) :
    (a.values j).ops ≤ 66 * P.axes^5 := by
  let p := a.axis j
  have h₀ := Stage.scale P
  have hd := P.extents.2.1
  have h₁ := Round.rate_bound P.extents.1 hd h₀.2.2.1 h₀.2.2.2.2.2
  have h₂ := (a.size j).trans (Nat.mul_le_mul_right P.knots ht)
  have he := P.extents.2.2.2.2.2
  have nt : t ≤ P.axes := by
    have : 1 ≤ P.knots := by unfold Problem.knots;omega
    have := (Nat.mul_le_mul_left P.budget this)
    omega
  have cn : p.n ≤ P.axes := p.size.trans (Nat.add_le_add_right h₂ 1 |>.trans he)
  have ck : p.keys.card ≤ 2*P.axes := by unfold Profile.n at cn;omega
  let kcost := P.axes*(48*P.axes^3)
  have cost (x : ℝ) : (a.value j x).ops ≤ kcost :=
    (a.valueCost j x).trans (Nat.mul_le_mul nt h₁)
  have bound : (a.values j).ops ≤ 4*p.keys.card^2 + p.n*(2+kcost) := by
    unfold values
    dsimp only [Scalar.bind]
    rw [Profile.ordered_ops]
    apply Nat.add_le_add_left
    conv => rhs;lhs;rw [← Fintype.card_fin p.n]
    apply Scalar.table_ops
    intro i
    exact Nat.add_le_add_left (cost _) _
  refine bound.trans ?_
  calc
    _ ≤ 4*(2*P.axes)^2 + P.axes*(2+kcost) := by gcongr
    _ ≤ _ := by
      have s : P.axes^2 ≤ P.axes^5 := pow_le_pow_right₀ P.extents.1 (by decide)
      have r : P.axes^1 ≤ P.axes^5 := pow_le_pow_right₀ P.extents.1 (by decide)
      unfold kcost
      nlinarith

theorem prepare_bound [Nonempty J] (ht : t ≤ P.budget) : a.prepareOps ≤ 66*P.axes^6 := by
  have h := sum_le_sum (s := univ) fun j _ => a.values_ops ht j
  rw [sum_const,card_univ,smul_eq_mul] at h
  refine h.trans ?_
  refine (Nat.mul_le_mul_right _ P.extents.2.1).trans_eq ?_
  ring

theorem plan_budget [Nonempty J] (ht : t ≤ P.budget) :
    a.prepareOps + a.splitOps ≤ P.profileWork := by
  refine (Nat.add_le_add (a.prepare_bound ht) (a.split_bound ht)).trans ?_
  have e := Stage.scale P
  have h : 2^3 ≤ P.axes^3 := Nat.pow_le_pow_left e.1 3
  have g := Nat.mul_le_mul_right (P.axes^3) h
  unfold Problem.profileWork
  nlinarith

end Store
end FixedPoint
