import FixedPoint.RationalProjection

noncomputable section
open Finset
namespace FixedPoint.RatGame
open One.Paper Arrays
variable {C R : Type} [Fintype C] [Fintype R]

def RationalMatrix (M : R → Constraint C) : Prop :=
  ∀ r, (M r).rhs ∈ Q ∧ ∀ i, (M r).values i ∈ Q

theorem fix_product (f : ℝ →ₗ[ℚ] ℝ) (x : ℝ) {y : ℝ} (h : y ∈ Q) :
    f (x*y) = f x*y := by
  obtain ⟨q,rfl⟩ := h
  simpa [Rat.smul_def,mul_comm] using f.map_smul q x

theorem reflect_dot (x y v : C → ℝ) :
    dot (fun i => 2*x i - y i) v = 2*dot x v - dot y v := by
  simp only [dot,sub_mul,mul_assoc,sum_sub_distrib,mul_sum]

/-- A finite system with rational constraints has a rational optimum whenever
its minimum is attained. Both a projected point and its reflection are feasible,
so optimality forces equality of all three objective values. -/
theorem rational_optimum (M : R → Constraint C) (c : C → ℝ)
    (h : ∃ x, optimal M c x) (b : RationalMatrix M) :
    ∃ y, optimal M c y ∧ ∀ i, y i ∈ Q := by
  obtain ⟨x,hx,hmin⟩ := h
  let s := fun r => (M r).rhs - dot x (M r).values
  have pos (r) : 0 ≤ s r := by
    apply sub_nonneg.mpr
    have e := hx r
    unfold Constraint.holds at e
    split at e
    · exact e.le
    · exact e
  obtain ⟨f,q,one,good⟩ := project_slack s pos
  let y := fun i => f (x i)
  have slack (r) : f (s r) = (M r).rhs - dot y (M r).values := by
    have a := fix_product f 1 (b r).1
    rw [one_mul,one,one_mul] at a
    unfold s
    rw [map_sub,a, dot, map_sum,dot]
    exact congrArg ((M r).rhs - ·) (sum_congr rfl fun i _ => fix_product f (x i) ((b r).2 i))
  have ok (r) : (M r).holds y ∧ (M r).holds (fun i => 2*x i-y i) := by
    have a := good r
    rw [slack] at a
    have e := hx r
    unfold Constraint.holds at e ⊢
    unfold s at a
    split <;> rename_i hr <;> simp only [hr,ite_true,Bool.false_eq_true,ite_false] at e
    · have z : s r = 0 := sub_eq_zero.mpr e.symm
      have g := slack r
      rw [z,map_zero] at g
      rw [reflect_dot]
      constructor <;> linarith
    · rw [reflect_dot]
      constructor <;> linarith
  have hy := hmin _ (fun r => (ok r).2)
  rw [reflect_dot] at hy
  exact ⟨y,⟨fun r => (ok r).1,fun z hz => by linarith [hmin z hz]⟩,fun i => q _⟩

def RationalLP (O : Arrays.Backend) := ∀ {C R : Type} [Fintype C] [Fintype R]
    (M : R → Constraint C) (c : C → ℝ) (h), RationalMatrix M → (∀ i, c i ∈ Q) →
    ∀ i, (O.minimize M c h).val i ∈ Q

theorem rational_solver : ∃ O : Arrays.Backend, RationalLP O := by
  classical
  have pick {C R : Type} [Fintype C] [Fintype R] (M : R → Constraint C) (c : C → ℝ)
      (h : ∃ x, optimal M c x) :
      ∃ z : {x // optimal M c x}, RationalMatrix M → ∀ i, z.val i ∈ Q := by
    by_cases b : RationalMatrix M
    · obtain ⟨y,hy,q⟩ := rational_optimum M c h b
      exact ⟨⟨y,hy⟩,fun _ => q⟩
    · exact ⟨⟨h.choose,h.choose_spec⟩,fun t => (b t).elim⟩
  exact ⟨⟨fun M c h => (pick M c h).choose⟩,fun M c h b _ => (pick M c h).choose_spec b⟩

end FixedPoint.RatGame
