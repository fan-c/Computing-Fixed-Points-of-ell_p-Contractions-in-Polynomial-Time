import FixedPoint.FiniteScans

noncomputable section
open Finset Real
namespace FixedPoint.RatGame.Flip
variable {H L : Type} [Fintype H] [Nonempty H] [Fintype L]

def norm (x : H → ℝ) := univ.sup' univ_nonempty (fun h => |x h|)
def unitVec (x : H → ℝ) (h : H) := x h / norm x

theorem component (x : H → ℝ) (h : H) : |x h| ≤ norm x :=
  le_sup' (fun i => |x i|) (mem_univ h)

theorem unit_bound (x : H → ℝ) (h : H) : |unitVec x h| ≤ 1 := by
  by_cases hx : norm x = 0
  · simp [unitVec,hx]
  have hp : 0 < norm x := lt_of_le_of_ne ((abs_nonneg _).trans (component x h)) (Ne.symm hx)
  rw [unitVec,abs_div,abs_of_pos hp,div_le_iff₀ hp,one_mul]
  exact component x h

theorem unit_sq (x : H → ℝ) (hx : 0 < norm x) : 1 ≤ ∑ h, (unitVec x h)^2 := by
  obtain ⟨i,_,hi⟩ := exists_mem_eq_sup' univ_nonempty (fun i => |x i|)
  have e : |unitVec x i| = 1 := by
    rw [unitVec,abs_div,abs_of_pos hx,← hi];exact div_self hx.ne'
  have k : unitVec x i ^ 2 = 1 := by rw [← sq_abs,e,one_pow]
  exact k.ge.trans (single_le_sum (fun h _ => sq_nonneg (unitVec x h)) (mem_univ i))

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
  0 < norm (ξ e) ∧ |proj (W T ξ χ) (ξ e)| ≤ 2/3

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
  rw [hid]
  have e2 := unit_sq _ he.1
  have hh := abs_le.mp he.2
  unfold sign
  split <;> linarith


omit [DecidableEq L] in
theorem energy_lower {T : ℝ} (hc : (Fintype.card L : ℝ) ≤ T)
    (ξ : L → H → ℝ) (χ : L → Bool) :
    Fintype.card H * (4*T^2) ≤ energy (W T ξ χ) := by
  have hT : 0 ≤ T := le_trans (by positivity) hc
  refine le_trans (b := ∑ _ : H, 4*T^2) (by simp) (sum_le_sum fun h _ => ?_)
  have h := (W_bounds hc ξ χ h).1
  nlinarith

def spins {T : ℝ} (hc : (Fintype.card L:ℝ) ≤ T) (ξ : L → H → ℝ) : (n : ℕ) →
    {χ : L → Bool // (∀ i, ¬Eligible T ξ χ i) ∨ Fintype.card H * (4*T^2) + (n:ℝ)*(4/3) ≤ energy (W T ξ χ)}
  | 0 => ⟨fun _ => true,Or.inr (by
      rw [Nat.cast_zero,zero_mul,add_zero];exact energy_lower hc ξ _)⟩
  | n+1 => by
    classical
    let z := spins hc ξ n
    let tests := fun i => decide (Eligible T ξ z.val i)
    by_cases h : ∃ i, tests i = true
    · let i := Scan.first (fun i => tests i = true) h
      have hi := show Eligible T ξ z.val i.val from of_decide_eq_true i.property
      have h₀ := z.property.resolve_left (fun no => no i.val hi)
      refine ⟨flip z.val i.val,Or.inr ?_⟩
      rw [Nat.cast_succ]
      linarith [flip_gain hi]
    · exact ⟨z.val,Or.inl (fun i ok => h ⟨i,decide_eq_true ok⟩)⟩

def flipBudget (l : ℕ) (T : ℝ) := ⌊9*l*T^2⌋₊ + 1

def signs {T : ℝ} (hc : (Fintype.card L:ℝ) ≤ T) (ξ : L → H → ℝ) :
    {χ : L → Bool // ∀ e, ¬Eligible T ξ χ e} := by
  let z := spins hc ξ (flipBudget (Fintype.card H) T)
  refine ⟨z.val,z.property.resolve_right ?_⟩
  intro he
  have upper := energy_upper hc ξ z.val
  have h := Nat.lt_floor_add_one (9*(Fintype.card H:ℝ)*T^2)
  unfold flipBudget at he
  push_cast at he
  linarith

def distribution {T : ℝ} (hT : 0 < T) (hc : (Fintype.card L : ℝ) ≤ T)
    (ξ : L → H → ℝ) (α : L → ℝ) (large : ∀ e, ∃ h, α e ≤ |ξ e h|) :
    {θ : Law H // ∀ e, (1 / (6 * Fintype.card H * T)) * α e ≤ |θ.avg (ξ e)|} := by
  let s := signs hc ξ
  let χ := s.val
  have hχ : ∀ e, ¬Eligible T ξ χ e := s.property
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
    have hid : θ.avg (ξ e) = norm (ξ e) * proj (W T ξ χ) (ξ e) / z := by
      simp only [θ, Law.avg, proj, unitVec, mul_sum, sum_div]
      apply sum_congr rfl
      intro i _
      field_simp
    rw [hid, abs_div, abs_of_pos hz, abs_mul, abs_of_pos pn,
      one_div, inv_mul_eq_div, div_le_div_iff₀ (by positivity) hz]
    have le := mul_le_mul han hz' hz.le pn.le
    nlinarith [mul_lt_mul_of_pos_right hpr
      (show 0 < norm (ξ e) * (6 * Fintype.card H * T) by positivity)]
  · exact le_trans (mul_nonpos_of_nonneg_of_nonpos (by positivity) (le_of_not_gt ha))
      (abs_nonneg _)

end FixedPoint.RatGame.Flip
