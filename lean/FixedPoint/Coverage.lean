import FixedPoint.FiniteResources

/-! Links between scalar instruction counts and the corresponding terms
of the public resource schedules. -/
noncomputable section
namespace FixedPoint

variable {J : Type} [Fintype J] [Nonempty J] [DecidableEq J]

namespace One.Counting
variable {P : Input J} {p : J → Law (Fin P.mesh)} {t : ℕ}

omit [DecidableEq J] in
theorem point_slot (s : Bands.Memory P p t) (a : Evaluator P) (z : J → ℝ) :
    (response s a P.precision z).ops ≤ Cost.point (Fintype.card J) t P.depth := by
  refine (response_ops s a P.precision z).trans ?_
  unfold Cost.point Cost.rank Cost.digits Input.depth
  gcongr
  exact Nat.le_add_right _ _

omit [Nonempty J] in
theorem tangent_slot {G : Map J} {h δ β : ℝ} {o : Oracle G h δ}
    {n u c} (w : Walk o β n u c) (r : ℝ) (μ : Law (Sign J × c.A)) :
    (tangent r μ (pool h c)).ops ≤ Cost.signed (Fintype.card J) (poolLimit (Fintype.card J)) := by
  have b := tangent_budget r μ (pool h c) w.pool_size
  unfold Cost.signed poolLimit
  omega

end One.Counting

open EAH Ellipsoid
namespace Problem
variable (P : Problem J)

omit [Nonempty J] [DecidableEq J] in
theorem extents :
    1 ≤ P.axes ∧ Fintype.card J ≤ P.axes ∧ 2*Fintype.card J ≤ P.axes ∧
    Fintype.card J*P.ne ≤ P.axes ∧ max P.nf P.outerDim ≤ P.axes ∧
    P.budget*P.knots + 1 ≤ P.axes := by
  unfold axes cols pairVariables
  omega

omit [Nonempty J] [DecidableEq J] in
theorem cut_slot {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
    (h : Fintype.card I ≤ max P.nf P.outerDim) (e : Shape I) (v : I → ℝ) :
    (Dense.cut e v).ops ≤ P.cutWork := by
  refine (Dense.cut_ops _ _).trans ?_
  have le := h.trans P.extents.2.2.2.2.1
  unfold cutWork
  gcongr
  norm_num

omit [Nonempty J] [DecidableEq J] in
theorem fine_lp :
    pairVariables P.nf P.Nf ≤ P.cols ∧ pairConstraints P.nf P.Nf ≤ P.rows ∧
    P.Nf ≤ P.cols ∧ Simplex.rows P.Nf P.nf ≤ P.rows :=
  P.formats (le_max_left _ _) (le_max_left _ _)

omit [Nonempty J] [DecidableEq J] in
theorem coarse_lp :
    pairVariables P.outerDim P.Nc ≤ P.cols ∧ pairConstraints P.outerDim P.Nc ≤ P.rows ∧
    P.Nc ≤ P.cols ∧ Simplex.rows P.Nc P.outerDim ≤ P.rows :=
  P.formats (le_max_right _ _) (le_max_right _ _)

end Problem
variable {P : Problem J} {b : State J} {n : ℕ}

omit [Nonempty J] [DecidableEq J] in
theorem Store.cdf_slot (mem : Store P b n) (hn : n ≤ P.budget) (j : J) (x : ℝ) :
    ((mem.axis j).measure x).ops ≤ 21*P.axes := by
  have h := (mem.size j).trans (Nat.mul_le_mul_right P.knots hn)
  have e := P.extents.2.2.2.2.2
  have a := (mem.axis j).read_ops x
  omega

namespace Stage
variable (s : Stage P b)

omit [Nonempty J] [DecidableEq J] in
theorem search_slot (k : J → ℕ) (hk : ∀ j, k j < s.r.frame.ax.n j) (q : FineGuess J) :
    (Scalar.point (s.r.frame.cell k hk) s.r.steps q).ops + P.cutWork ≤ P.fineWork := by
  have h := Scalar.point_ops (s.r.frame.cell k hk) s.r.steps q
  change _ ≤ Fintype.card J * (64*(P.bisections+1)*(P.S+1)^2) at h
  rw [Problem.fineWork,add_comm P.cutWork]
  refine Nat.add_le_add_right (h.trans ?_) _
  have e := P.extents.2.1
  calc
    _ ≤ P.axes * (64*(P.bisections+1)*(P.S+1)^2) := Nat.mul_le_mul_right _ e
    _ = _ := by ring

omit [Nonempty J] [DecidableEq J] in
theorem scan_slot (ξ : s.r.grid.Active → Hyp J → ℝ) (χ : s.r.grid.Active → Bool) :
    (Bang.ScanCost.flags s.r.grid.T ξ χ).ops ≤ 32*P.axes^4 := by
  have hh : Fintype.card (Hyp J) ≤ P.axes := by
    rw [Fintype.card_prod,Fintype.card_bool,mul_comm]
    exact P.extents.2.2.1
  have hl : Fintype.card s.r.grid.Active ≤ P.axes := by
    refine (Fintype.card_subtype_le _).trans ?_
    rw [Fintype.card_prod,Fintype.card_fin,s.fine]
    exact P.extents.2.2.2.1
  exact Bang.ScanCost.bound _ _ _ P.extents.1 hh hl

end Stage

/-- The actual stage uses the fixed scale from the two generated chains. -/
theorem Store.spin_fuel (a : Store P b n) :
    Bang.flipBudget (Fintype.card (Hyp J)) a.plan.r.grid.T = P.spins := rfl

theorem Store.flip_slots (a : Store P b n) (ξ : a.plan.r.grid.Active → Hyp J → ℝ)
    (χ : Fin P.spins → a.plan.r.grid.Active → Bool) :
    P.cutWork + ∑ i, (Bang.ScanCost.flags a.plan.r.grid.T ξ (χ i)).ops ≤ P.coarseWork := by
  have h := Finset.sum_le_sum (s := Finset.univ) fun i _ => a.plan.scan_slot ξ (χ i)
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul] at h
  unfold Problem.coarseWork
  apply Nat.add_le_add_left
  refine h.trans ?_
  rw [← mul_assoc]
  apply Nat.mul_le_mul_right
  omega

end FixedPoint
