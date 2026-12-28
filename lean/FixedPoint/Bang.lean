import FixedPoint.Basic

/-! Quantitative Bang sign flips. W is 2T times the vector ω of Lemma 3.5.
This removes the denominators from the potential argument. -/
noncomputable section
open Finset
namespace FixedPoint.Bang
variable {H L : Type} [Fintype H] [Fintype L]

def norm₂ (x : H → ℝ) := Real.sqrt (∑ h, x h ^ 2)
def unitVec (x : H → ℝ) (h : H) := x h / norm₂ x

theorem component (x : H → ℝ) (h : H) : |x h| ≤ norm₂ x := by
  unfold norm₂
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (single_le_sum (fun i _ => sq_nonneg (x i)) (mem_univ h))

theorem unit_bound (x : H → ℝ) (h : H) : |unitVec x h| ≤ 1 := by
  by_cases hx : norm₂ x = 0
  · simp [unitVec, hx]
  have hp : 0 < norm₂ x := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hx)
  rw [unitVec, abs_div, abs_of_pos hp, div_le_iff₀ hp, one_mul]
  exact component x h

theorem unit_sq (x : H → ℝ) (hx : 0 < norm₂ x) : ∑ h, (unitVec x h)^2 = 1 := by
  simp only [unitVec, div_pow, ← sum_div]
  apply (div_eq_iff (pow_ne_zero 2 hx.ne')).mpr
  rw [one_mul, norm₂, Real.sq_sqrt (sum_nonneg fun i _ => sq_nonneg _)]

def sign (b : Bool) : ℝ := if b then 1 else -1
def W (T : ℝ) (ξ : L → H → ℝ) (χ : L → Bool) (h : H) :=
  3*T + ∑ e, sign (χ e) * unitVec (ξ e) h
def energy (u : H → ℝ) := ∑ h, u h ^ 2
def proj (u x : H → ℝ) := ∑ h, u h * unitVec x h

theorem W_bounds {T : ℝ} (hc : (Fintype.card L : ℝ) ≤ T)
    (ξ : L → H → ℝ) (χ : L → Bool) (h : H) :
    2*T ≤ W T ξ χ h ∧ W T ξ χ h ≤ 4*T := by
  have hg : |∑ e, sign (χ e) * unitVec (ξ e) h| ≤ T := by
    refine (abs_sum_le_sum_abs _ _).trans
      ((sum_le_sum (g := fun _ => (1 : ℝ)) fun e _ => ?_).trans (by simpa using hc))
    rw [abs_mul, show |sign (χ e)| = 1 by unfold sign; split <;> norm_num, one_mul]
    exact unit_bound _ _
  unfold W
  obtain ⟨ha,hb⟩ := abs_le.mp hg
  constructor <;> linarith

theorem energy_upper {T : ℝ} (hc : (Fintype.card L : ℝ) ≤ T)
    (ξ : L → H → ℝ) (χ : L → Bool) :
    energy (W T ξ χ) ≤ Fintype.card H * (16 * T^2) := by
  have hT : 0 ≤ T := le_trans (by positivity) hc
  refine (sum_le_sum (s := univ) (f := fun h => (W T ξ χ h)^2)
    (g := fun _ => 16 * T^2) fun h _ => ?_).trans_eq (by simp)
  obtain ⟨hl,hu⟩ := W_bounds hc ξ χ h
  nlinarith [mul_nonneg (sub_nonneg.mpr hu) (show 0 ≤ 4*T + W T ξ χ h by linarith)]

variable [DecidableEq L]
def flip (χ : L → Bool) (e t : L) := if t = e then !(χ t) else χ t

theorem flip_W (T : ℝ) (ξ : L → H → ℝ) (χ : L → Bool) (e : L) (h : H) :
    W T ξ (flip χ e) h = W T ξ χ h - 2 * sign (χ e) * unitVec (ξ e) h := by
  unfold W
  have he : ∀ i, sign (flip χ e i) * unitVec (ξ i) h =
      sign (χ i) * unitVec (ξ i) h - (if i = e then 2 * sign (χ e) * unitVec (ξ e) h else 0) := by
    intro i
    by_cases hi : i = e
    · subst i; cases hh : χ e <;> simp [flip, sign, hh] <;> ring
    · simp [flip, hi]
  simp_rw [he, sum_sub_distrib]
  simp [add_sub_assoc]

def Eligible (T : ℝ) (ξ : L → H → ℝ) (χ : L → Bool) (e : L) :=
  0 < norm₂ (ξ e) ∧ |proj (W T ξ χ) (ξ e)| ≤ 2/3

theorem flip_gain {T : ℝ} {ξ : L → H → ℝ} {χ : L → Bool} {e : L}
    (he : Eligible T ξ χ e) :
    energy (W T ξ χ) + 4/3 ≤ energy (W T ξ (flip χ e)) := by
  have hs : sign (χ e) ^ 2 = 1 := by unfold sign; split <;> norm_num
  have hid : energy (W T ξ (flip χ e)) = energy (W T ξ χ) +
      4 * (∑ h, unitVec (ξ e) h ^ 2) - 4 * sign (χ e) * proj (W T ξ χ) (ξ e) := by
    simp only [energy, proj, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    rw [flip_W, sub_sq, mul_pow, mul_pow, hs]
    ring
  rw [hid, unit_sq _ he.1]
  have hh := abs_le.mp he.2
  unfold sign
  split <;> linarith

/-- Any legal sequence has at most 12 times card H times T squared flips. -/
theorem flip_count {T : ℝ} (hc : (Fintype.card L : ℝ) ≤ T)
    (ξ : L → H → ℝ) (χ : ℕ → L → Bool) (n : ℕ)
    (walk : ∀ i < n, ∃ e, Eligible T ξ (χ i) e ∧ χ (i+1) = flip (χ i) e) :
    (n : ℝ) ≤ 12 * Fintype.card H * T^2 := by
  have lb : ∀ i ≤ n, (i : ℝ) * (4/3) ≤ energy (W T ξ (χ i)) := by
    intro i
    induction i with
    | zero => intro _; simp only [Nat.cast_zero, zero_mul]; exact sum_nonneg fun _ _ => sq_nonneg _
    | succ i ih =>
      intro hi
      obtain ⟨e, he, eq⟩ := walk i hi
      rw [eq, Nat.cast_succ]
      linarith [flip_gain he, ih (Nat.le_of_succ_le hi)]
  linarith [lb n le_rfl, energy_upper hc ξ (χ n)]

/-- The next sign vector uses one eligible direction. In case of ties
the proof works with any choice from the finite set of eligible directions. -/
def sweep (T : ℝ) (ξ : L → H → ℝ) (χ : L → Bool) := by
  classical
  exact if h : ∃ e, Eligible T ξ χ e then flip χ h.choose else χ

def iterate (T : ℝ) (ξ : L → H → ℝ) : ℕ → L → Bool
  | 0 => fun _ => true
  | n+1 => sweep T ξ (iterate T ξ n)

theorem stabilize {T : ℝ} (hc : (Fintype.card L:ℝ) ≤ T) (ξ : L → H → ℝ) :
    ∃ n : ℕ, (n:ℝ) ≤ 12 * Fintype.card H * T^2 ∧ ∀ e, ¬Eligible T ξ (iterate T ξ n) e := by
  classical
  let B := 12 * Fintype.card H * T^2
  by_contra! bad
  have walk : ∀ i < ⌊B⌋₊ + 1, ∃ e, Eligible T ξ (iterate T ξ i) e ∧
      iterate T ξ (i+1) = flip (iterate T ξ i) e := by
    intro i hi
    have h : ∃ e, Eligible T ξ (iterate T ξ i) e :=
      bad i ((Nat.cast_le.mpr (Nat.le_of_lt_succ hi)).trans (Nat.floor_le (by unfold B; positivity)))
    exact ⟨h.choose, h.choose_spec, by rw [iterate, sweep, dif_pos h]⟩
  have le := flip_count hc ξ (iterate T ξ) _ walk
  rw [Nat.cast_add, Nat.cast_one] at le
  exact (Nat.lt_floor_add_one B).not_ge le

theorem stable {T : ℝ} (hc : (Fintype.card L : ℝ) ≤ T) (ξ : L → H → ℝ) :
    ∃ χ, ∀ e, ¬ Eligible T ξ χ e := by
  obtain ⟨n, _,hn⟩ := stabilize hc ξ
  exact ⟨iterate T ξ n, hn⟩

theorem mixture [Nonempty H] {T : ℝ} (hT : 0 < T) (hc : (Fintype.card L : ℝ) ≤ T)
    (ξ : L → H → ℝ) (α : L → ℝ) (large : ∀ e, ∃ h, α e ≤ |ξ e h|) :
    ∃ θ : Law H, ∀ e, (1 / (6 * Fintype.card H * T)) * α e ≤ |θ.avg (ξ e)| := by
  obtain ⟨χ, hχ⟩ := stable hc ξ
  let z := ∑ h, W T ξ χ h
  have hz : 0 < z := sum_pos (fun h _ => by linarith [(W_bounds hc ξ χ h).1]) univ_nonempty
  have hz' : z ≤ (Fintype.card H : ℝ) * (4*T) :=
    (sum_le_sum (s := univ) fun h _ => (W_bounds hc ξ χ h).2).trans_eq (by simp)
  let θ : Law H := ⟨fun h => W T ξ χ h / z, fun h =>
    div_nonneg (by linarith [(W_bounds hc ξ χ h).1]) hz.le,
    by rw [← sum_div]; exact div_self hz.ne'⟩
  refine ⟨θ, fun e => ?_⟩
  obtain ⟨h, hh⟩ := large e
  have han := hh.trans (component (ξ e) h)
  have hd : 0 < (Fintype.card H : ℝ) := by exact_mod_cast Fintype.card_pos
  by_cases ha : 0 < α e
  · have pn := ha.trans_le han
    have hpr : 2/3 < |proj (W T ξ χ) (ξ e)| :=
      lt_of_not_ge fun hb => hχ e ⟨pn, hb⟩
    have hid : θ.avg (ξ e) = norm₂ (ξ e) * proj (W T ξ χ) (ξ e) / z := by
      simp only [θ, Law.avg, proj, unitVec, mul_sum, sum_div]
      apply sum_congr rfl
      intro i _
      field_simp
    rw [hid, abs_div, abs_of_pos hz, abs_mul, abs_of_pos pn,
      one_div, inv_mul_eq_div, div_le_div_iff₀ (by positivity) hz]
    have le := mul_le_mul han hz' hz.le pn.le
    nlinarith [mul_lt_mul_of_pos_right hpr
      (show 0 < norm₂ (ξ e) * (6 * Fintype.card H * T) by positivity)]
  · exact le_trans (mul_nonpos_of_nonneg_of_nonpos (by positivity) (le_of_not_gt ha))
      (abs_nonneg _)

end FixedPoint.Bang
