import FixedPoint.Rewards

/-! Multiplicative weights. Each atom represents its total mass, so there is
no bound on the size of an individual density or reward. -/
noncomputable section
open Finset Real
namespace FixedPoint
variable {J A : Type} [Fintype J] [Fintype A]

def Law.step (w : Law A) (r : A → ℝ) (hr : ∀ u, 0 ≤ r u) : Law A where
  w u := w.w u * (1 + r u / 2) / (1 + w.avg r / 2)
  pos u := by
    have := w.ge hr
    have := hr u
    have := w.pos u
    positivity
  total := by
    have ha := w.ge hr
    rw [← sum_div, div_eq_iff (by positivity : 1 + w.avg r / 2 ≠ 0)]
    simp only [mul_add, mul_one, ← mul_div_assoc, sum_add_distrib,
      ← sum_div, w.total, one_mul, Law.avg]

def gain := log (3/2) - 3/8

theorem gain_pos : 0 < gain := by
  apply sub_pos.mpr
  rw [← Real.exp_lt_exp, Real.exp_log (by norm_num : (0:ℝ) < 3/2)]
  have ht := (abs_le.mp (Real.exp_bound (x := 3/8) (by norm_num)
    (n := 3) (by norm_num))).2
  norm_num [sum_range_succ, Nat.factorial] at ht
  linarith

theorem gain_exp : rexp gain = 3/2 / rexp (3/8) := by
  rw [gain, Real.exp_sub, Real.exp_log (by norm_num : (0:ℝ) < 3/2)]

omit [Fintype J] in
theorem prod_gain (s : Finset J) (r : J → ℝ) (hr : ∀ j, 0 ≤ r j) :
    1 + ∑ j ∈ s, r j ≤ ∏ j ∈ s, (1 + r j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    rw [sum_insert hj, prod_insert hj]
    have hsum := sum_nonneg (s := s) fun i _ => hr i
    have hprod := mul_le_mul_of_nonneg_left ih (show 0 ≤ 1 + r j by linarith [hr j])
    nlinarith [mul_nonneg (hr j) hsum]

variable [DecidableEq J]

def mass (w : J → Law A) (N : (J → A) → Prop) : ℝ :=
  ∑ y : J → A, flag (N y) * ∏ j, (w j).w (y j)

theorem mass_le (w : J → Law A) (N : (J → A) → Prop) : mass w N ≤ 1 := by
  unfold mass
  refine (sum_le_sum (g := fun y => ∏ j, (w j).w (y j)) fun y _ => ?_).trans_eq ?_
  · exact mul_le_of_le_one_left (prod_nonneg fun i _ => (w i).pos _)
      (by unfold flag; split <;> norm_num)
  · rw [← Fintype.prod_sum (κ := fun _ : J => A) (fun j => (w j).w)]
    simp [Law.total]

theorem initial_mass (w : J → Law A) (near : J → A → Prop) {ρ : ℝ} (hr : 0 ≤ ρ)
    (h : ∀ j, ρ ≤ (w j).avg (fun a => flag (near j a))) :
    ρ ^ Fintype.card J ≤ mass w (fun y => ∀ j, near j (y j)) := by
  classical
  calc
    _ = ∏ _ : J, ρ := by simp
    _ ≤ ∏ j, (w j).avg (fun a => flag (near j a)) :=
      prod_le_prod (fun _ _ => hr) fun j _ => h j
    _ = _ := by
      unfold Law.avg mass
      rw [Fintype.prod_sum]
      apply sum_congr rfl
      intro y _
      rw [prod_mul_distrib, mul_comm]
      by_cases h : ∀ j, near j (y j)
      · simp [flag_yes h, fun j => flag_yes (h j)]
      · rw [flag_no h]
        push_neg at h
        obtain ⟨j,hj⟩ := h
        rw [prod_eq_zero (mem_univ j) (flag_no hj)]

omit [DecidableEq J] in
theorem normalizers {w : J → Law A} {R : J → A → ℝ} {N : (J → A) → Prop}
    (h : Valid w N R) :
    (∏ j, (1 + (w j).avg (R j) / 2)) ≤ rexp (3 / 8) := by
  calc
    _ ≤ ∏ j, rexp ((w j).avg (R j) / 2) := by
      apply prod_le_prod
      · intro j _
        have := (w j).ge (h.nonneg j)
        positivity
      · intro j _
        rw [add_comm]
        exact Real.add_one_le_exp _
    _ ≤ _ := by rw [← Real.exp_sum, ← sum_div, Real.exp_le_exp]; linarith [h.cost]

def update {w : J → Law A} {N : (J → A) → Prop} {R : J → A → ℝ}
    (h : Valid w N R) := fun j => (w j).step (R j) (h.nonneg j)

theorem mass_step {w : J → Law A} {R : J → A → ℝ} {N : (J → A) → Prop}
    (h : Valid w N R) : rexp gain * mass w N ≤ mass (update h) N := by
  unfold mass
  rw [mul_sum]
  apply sum_le_sum
  intro y _
  by_cases hy : N y
  · simp only [flag_yes hy, one_mul, update, Law.step, prod_div_distrib, prod_mul_distrib]
    rw [gain_exp, mul_comm, ← mul_div_assoc]
    have hnp : 0 ≤ ∏ j, (w j).w (y j) := prod_nonneg fun j _ => (w j).pos _
    have hden : 0 < ∏ j, (1 + (w j).avg (R j) / 2) := by
      apply prod_pos
      intro j _
      have := (w j).ge (h.nonneg j)
      positivity
    have hnum : (3:ℝ)/2 ≤ ∏ j, (1 + R j (y j)/2) := by
      refine le_trans ?_ (prod_gain univ (fun j => R j (y j) / 2)
        (fun j => div_nonneg (h.nonneg j (y j)) (by norm_num)))
      rw [← sum_div]
      linarith [h.cover y hy]
    exact div_le_div₀ (mul_nonneg hnp (le_trans (by norm_num) hnum))
      (mul_le_mul_of_nonneg_left hnum hnp) hden (normalizers h)
  · simp [flag_no hy]

def Tmw (d : ℕ) (ρ : ℝ) : ℕ := ⌊(d : ℝ) * log (1/ρ) / gain⌋₊ + 1

theorem budget_exhausted (d : ℕ) {ρ : ℝ} (hρ : 0 < ρ) :
    1 < rexp ((Tmw d ρ : ℝ) * gain) * ρ ^ d := by
  rw [← Real.log_lt_log_iff (by norm_num) (by positivity), Real.log_one,
    Real.log_mul (by positivity) (by positivity), Real.log_exp, Real.log_pow]
  have h := (div_lt_iff₀ gain_pos).mp
    (Nat.lt_floor_add_one ((d:ℝ) * log (1/ρ) / gain))
  rw [one_div, Real.log_inv] at h
  unfold Tmw
  push_cast
  rw [one_div, Real.log_inv]
  linarith

/-- Valid failed rounds cannot continue for the full MW budget. -/
theorem terminate (w : ℕ → J → Law A) (N : (J → A) → Prop) {ρ : ℝ}
    (hρ : 0 < ρ) (init : ρ ^ Fintype.card J ≤ mass (w 0) N)
    (failed : ℕ → Prop)
    (step : ∀ t, failed t → ∃ R, ∃ h : Valid (w t) N R, w (t+1) = update h) :
    ∃ t < Tmw (Fintype.card J) ρ, ¬failed t := by
  by_contra! allFail
  have grow : ∀ t ≤ Tmw (Fintype.card J) ρ,
      rexp ((t:ℝ) * gain) * ρ ^ Fintype.card J ≤ mass (w t) N := by
    intro t
    induction t with
    | zero => simp [init]
    | succ t ih =>
      intro ht
      obtain ⟨R, h, hw⟩ := step t (allFail t ht)
      rw [hw, Nat.cast_succ, add_mul, one_mul, add_comm, Real.exp_add, mul_assoc]
      exact (mul_le_mul_of_nonneg_left (ih (Nat.le_of_succ_le ht))
        (Real.exp_pos _).le).trans (mass_step h)
  exact (budget_exhausted (Fintype.card J) hρ).not_ge
    ((grow _ le_rfl).trans (mass_le _ _))

end FixedPoint
