import FixedPoint.Storage

/-! Transfer the quantitative statements to the parameters of the ℓ_p draft.
This file concerns the scheduled real-arithmetic variant. -/
noncomputable section
open Real
namespace FixedPoint
namespace Problem
variable {J : Type} [Fintype J] [Nonempty J] (P : Problem J)

def lambda : ℕ := ⌈Real.logb 2 (2*(Fintype.card J:ℝ)/P.ε)⌉₊
def tau : ℝ := min 1 (P.p-1)
def paperBase : ℝ := (Fintype.card J:ℝ)*P.p*P.lambda/P.tau
def bound (k : ℕ) : ℝ := P.paperBase ^ ((18:ℝ)*k/P.tau)

omit [Nonempty J] in
theorem tau_pos : 0 < P.tau := lt_min zero_lt_one (sub_pos.mpr P.hp)

omit [Nonempty J] in
theorem inv_tau : 1 / P.tau = max 1 (1 / (P.p-1)) := by
  have hp := sub_pos.mpr P.hp
  rcases le_total 1 (P.p-1) with h|h
  · rw [tau,min_eq_left h,max_eq_left ((div_le_one hp).mpr h),div_one]
  · rw [tau,min_eq_right h,max_eq_right ((one_le_div hp).mpr h)]

theorem lambda_bounds : 1 ≤ (P.lambda:ℝ) ∧ log (1/P.ε) ≤ P.lambda := by
  have hd := d_one (J := J)
  have h : 2 ≤ 2*(Fintype.card J:ℝ)/P.ε :=
    (le_div_iff₀ P.hε).mpr (by linarith [P.hε1])
  have h₂ := Real.logb_le_logb_of_le (by norm_num : (1:ℝ) < 2) (by norm_num) h
  rw [Real.logb_self_eq_one (by norm_num : (1:ℝ) < 2)] at h₂
  have a : logb 2 (2*(Fintype.card J:ℝ)/P.ε) ≤ P.lambda := Nat.le_ceil _
  have b := h₂.trans a
  have hl : log (1/P.ε) ≤ log (2*(Fintype.card J:ℝ)/P.ε) :=
    Real.log_le_log (one_div_pos.mpr P.hε)
      (div_le_div_of_nonneg_right (by linarith) P.hε.le)
  rw [Real.logb,div_le_iff₀ (Real.log_pos (by norm_num : (1:ℝ) < 2))] at a
  have hc : log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  exact ⟨b,hl.trans (a.trans (mul_le_of_le_one_right (by positivity) hc))⟩

theorem paperBase_bounds :
    2 ≤ P.paperBase ∧ (Fintype.card J:ℝ) ≤ P.paperBase ∧
      P.p ≤ P.paperBase ∧ (P.lambda:ℝ) ≤ P.paperBase ∧ 1/P.tau ≤ P.paperBase := by
  have hd := d_one (J := J)
  have hp := P.hp.le
  have hl := P.lambda_bounds.1
  have hd' := one_le_mul_of_one_le_of_one_le hd hp
  have hdl := one_le_mul_of_one_le_of_one_le hd' hl
  have ht := P.tau_pos
  have hb : (Fintype.card J:ℝ)*P.p*P.lambda ≤ P.paperBase :=
    (le_div_iff₀ ht).mpr (mul_le_of_le_one_right (zero_le_one.trans hdl) (min_le_left _ _))
  have hdp := (le_mul_of_one_le_right (zero_le_one.trans hd') hl).trans hb
  have h₂ : 2*P.tau ≤ P.p := by
    unfold tau
    rcases le_total 1 (P.p-1) with h|h
    · rw [min_eq_left h]; linarith
    · rw [min_eq_right h]; linarith
  have hpd : P.p ≤ (Fintype.card J:ℝ)*P.p := le_mul_of_one_le_left (zero_le_one.trans hp) hd
  exact ⟨(le_div_iff₀ ht).mpr ((h₂.trans hpd).trans
    (le_mul_of_one_le_right (zero_le_one.trans hd') hl)),
    (le_mul_of_one_le_right (zero_le_one.trans hd) hp).trans hdp,hpd.trans hdp,
    (le_mul_of_one_le_left (zero_le_one.trans hl) hd').trans hb,
    div_le_div_of_nonneg_right hdl ht.le⟩

theorem gain_lower : (1:ℝ)/128 ≤ gain := by
  unfold gain
  rw [le_sub_iff_add_le,Real.le_log_iff_exp_le (by norm_num : (0:ℝ)<3/2)]
  have h := (abs_le.mp (Real.exp_bound (x := 1/128+3/8) (by norm_num)
    (n := 4) (by norm_num))).2
  norm_num [Finset.sum_range_succ,Nat.factorial] at h
  linarith

theorem base_comparison : P.base.x ≤ P.paperBase ^ 18 := by
  obtain ⟨h,d,p,l,t⟩ := P.paperBase_bounds
  have a := P.lambda_bounds.2.trans l
  rw [P.inv_tau] at t
  have u := (le_max_right _ _).trans t
  have hg : 1 / gain ≤ 128 := (div_le_iff₀ gain_pos).mpr (by linarith [gain_lower])
  have b := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) h 17)
    (by linarith : 0 ≤ P.paperBase)
  rw [pow_succ P.paperBase 17]
  unfold base
  dsimp only
  linarith

/-- The factor 18 and the old polynomial degree are independent of p, d and ε. -/
theorem to_paper {x : ℝ} {k : ℕ} (h : P.envelope.Fits k x) : x ≤ P.bound k := by
  have hp : 0 ≤ P.paperBase := by linarith [P.paperBase_bounds.1]
  refine h.upper.trans ?_
  change (P.base.x ^ max 1 (1/(P.p-1))) ^ k ≤ _
  rw [← P.inv_tau,← Real.rpow_mul_natCast P.base.pos.le]
  refine (Real.rpow_le_rpow P.base.pos.le P.base_comparison
    (mul_nonneg (one_div_pos.mpr P.tau_pos).le (Nat.cast_nonneg k))).trans_eq ?_
  rw [← Real.rpow_natCast_mul hp]
  unfold bound
  push_cast
  congr 1
  ring

def bisections := Params.degree (P.ζ / (Fintype.card J:ℝ) / ((P.S:ℝ)*(P.S+1)+1))

theorem bisections_size : P.base.Fits 21 P.bisections := by
  have hd := d_one (J := J)
  have hd' := zero_lt_one.trans_le hd
  have hs := (P.S_size.times (P.S_size.plus P.base.unit)).plus P.base.unit
  have h₁ : 1 ≤ (P.S:ℝ)*(P.S+1)+1 := by
    exact le_add_of_nonneg_left (by positivity)
  exact ((P.zeta_size.logInv (P.constants.2.1.ln hd) P.zeta_pos hd').logInv
    (hs.ln h₁) (div_pos P.zeta_pos hd') (by positivity)).degree

def dimensionsLP := max P.nf P.outerDim + 1
def dualSize := P.constraints + P.dimensionsLP

theorem lp_sizes : P.envelope.Fits 368 P.dualSize := by
  have h : P.envelope.Fits 90 (max (P.nf:ℝ) (P.outerDim:ℝ)) :=
    ⟨by positivity,max_le P.dimensions.1.upper P.dimensions.2.upper⟩
  unfold dualSize dimensionsLP
  push_cast
  exact P.row_size.plus (h.plus P.envelope.unit)

end Problem

variable {J : Type} [Fintype J] [Nonempty J] [DecidableEq J]

/-- Uniform bounds in the notation of the ℓ_p draft, for every scheduled path.
The LP size includes a bound for both dual variables and primal rows. -/
theorem Schedule.headline {P : Problem J} {t : ℕ} {x : J → ℝ}
    (h : Schedule P P.start t x) :
    t ≤ P.budget ∧ InCube x ∧ dp P.p (P.F₀ x) x ≤ P.ε ∧
    ((t*P.Nc*P.Nf:ℕ):ℝ) ≤ P.bound 740 ∧
    ((t*(1+P.Nc):ℕ):ℝ) ≤ P.bound 375 ∧
    (P.dualSize:ℝ) ≤ P.bound 368 ∧
    ((P.budget*P.knots:ℕ):ℝ) ≤ P.bound 105 ∧
    (P.bisections:ℝ) ≤ P.bound 21 := by
  obtain ⟨ht,hx,hr⟩ := path_soundness h.path
  exact ⟨ht,hx,hr,(Nat.cast_le.mpr (Nat.mul_le_mul_right P.Nf (Nat.mul_le_mul_right P.Nc ht))).trans
    (P.to_paper P.query_size),
    (Nat.cast_le.mpr (Nat.mul_le_mul_right (1+P.Nc) ht)).trans (P.to_paper P.program_size),
    P.to_paper P.lp_sizes,P.to_paper P.storage_size,
    P.to_paper (P.bisections_size.up P.lift_base)⟩

theorem finite_p_scheduled (P : Problem J) :
    ∃ t x, Schedule P P.start t x ∧ t ≤ P.budget ∧ InCube x ∧ dp P.p (P.F₀ x) x ≤ P.ε ∧
    ((t*P.Nc*P.Nf:ℕ):ℝ) ≤ P.bound 740 ∧
    ((t*(1+P.Nc):ℕ):ℝ) ≤ P.bound 375 ∧
    (P.dualSize:ℝ) ≤ P.bound 368 ∧
    ((P.budget*P.knots:ℕ):ℝ) ≤ P.bound 105 ∧
    (P.bisections:ℝ) ≤ P.bound 21 := by
  obtain ⟨t,_,x,h,_⟩ := scheduled P
  exact ⟨t,x,h,h.headline⟩

end FixedPoint
