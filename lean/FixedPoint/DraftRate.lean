import FixedPoint.DraftParameters

/-! Rate of the controller with the actual simplex dimensions. -/
noncomputable section
open Real
namespace FixedPoint.Draft.Design
open Cost EAH View
variable {J : Type} [Fintype J] [Nonempty J] (P : Problem J)

theorem log_h : P.base.Fits 8 (log (1/h P)) := by
  have p := P.constants.2.2.1
  have r := P.constants.2.2.2.2
  have four := P.base.small (a := 4) (by norm_num) (by norm_num)
  have ht : P.base.Fits 1 (1/P.tau) := by
    rw [P.inv_tau]
    exact ⟨zero_le_one.trans (le_max_left _ _),max_le (P.base.unit.relax (by decide)).upper r.upper⟩
  have hp : 0 < P.p := by linarith [P.hp]
  exact (P.zeta_size.logInv ((four.times p).ln (by linarith [P.hp])) P.zeta_pos
    (by positivity)).logPow ht (by have := P.zeta_pos;positivity)

theorem k_size : P.base.Fits 11 (k P) := by
  have hp : 0 < P.p := by linarith [P.hp]
  have hq := (step P).2.2
  have z := log_le_sub_one_of_pos (inv_pos.mpr (zero_lt_one.trans hq))
  rw [log_inv] at z
  have f : (q P)⁻¹ ≤ 1-1/(8*P.p) := by
    rw [inv_le_iff_one_le_mul₀ (zero_lt_one.trans hq)]
    unfold q
    field_simp
    nlinarith [P.hp]
  have low : 1 ≤ log (q P)*(8*P.p) := by
    rw [← div_le_iff₀ (by positivity)]
    linarith
  have t := (log_h P).times ((P.base.small (a := 8) (by norm_num) (by norm_num)).times
    P.constants.2.2.1)
  apply Cost.Base.Fits.ceil
  apply t.weaken (div_nonneg (log_h P).zero (log_pos hq).le)
  rw [div_le_iff₀ (log_pos hq)]
  linarith [mul_le_mul_of_nonneg_left low (log_h P).zero]

theorem degree_size : P.base.Fits 9 (shape P).n :=
  (P.zeta_size.logInv ((P.base.small (a := 4) (by norm_num) (by norm_num)).ln (by norm_num))
    P.zeta_pos (by norm_num)).degree

theorem bits_size : P.base.Fits 10 (shape P).bits := (log_h P).degree

theorem S_size : P.base.Fits 23 (S P) := by
  unfold S Shape.Key Shape.Tag
  rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin,
    Fintype.card_option,Fintype.card_fin,Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat]
  exact ((P.base.small (a := 2) (by norm_num) (by norm_num)).times (k_size P).succ).times
    (degree_size P).succ

theorem width_size : P.base.Fits 8 (width P) := by
  have c := P.zeta_size.times P.constants.2.2.2.2
  rw [← mul_div_assoc,mul_one] at c
  exact P.base.unit.plus c

theorem L_size : P.base.Fits 36 (L P) :=
  ((((P.base.small (a := 96) (by norm_num) (by norm_num)).times (P.constants.2.1.pow 3)).times
    (S_size P)).times (width_size P)).ceil

theorem R_size : P.envelope.Fits 40 (R P) :=
  ((((P.base.small (a := 192) (by norm_num) (by norm_num)).times (P.constants.2.1.pow 2)).times
    (L_size P)).raise P.constants.2.2.2.2.zero).ceil

theorem mark_bound : P.envelope.Fits 49 (Fintype.card (scale P).Mark) :=
  (((P.envelope.small (a := 4) (by norm_num) (by norm_num)).times (R_size P)).times
    ((width_size P).up P.lift_base)).weaken (Nat.cast_nonneg _) (mark_size P)

theorem N_size : P.envelope.Fits 76 (scale P).N := by
  change P.envelope.Fits 76 (↑(L P*R P:ℕ):ℝ)
  rw [Nat.cast_mul]
  exact ((L_size P).up P.lift_base).times (R_size P)

theorem axes : P.envelope.Fits 90 (Inner.dim (scale P).shape) ∧
    P.envelope.Fits 90 (dim (scale P)) := by
  have d := P.constants.2.1.up P.lift_base
  have f := (S_size P).up P.lift_base
  have c := P.envelope.small (a := 2) (by norm_num) (by norm_num)
  constructor
  · rw [Inner.dim,Fintype.card_prod,Nat.cast_mul]
    exact (d.times f).relax (by decide)
  · rw [dim,Fintype.card_prod,Fintype.card_prod,Fintype.card_bool,
      Fintype.card_prod,Fintype.card_prod,Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,
      Nat.cast_mul,Nat.cast_ofNat]
    exact ((d.times c).times (d.times ((mark_bound P).times f))).relax (by decide)

theorem cuts : P.envelope.Fits 366 (Inner.steps (scale P).shape) ∧
    P.envelope.Fits 366 (steps (scale P)) :=
  ⟨Cost.calls Fintype.card_pos (axes P).1 P.zeta_pos (P.zeta_size.up P.lift_base),
    Cost.calls Fintype.card_pos (axes P).2 P.zeta_pos (P.zeta_size.up P.lift_base)⟩

theorem resources : P.envelope.Fits 740 (P.budget*Drive.queries (scale P):ℕ) ∧
    P.envelope.Fits 742 (P.budget*Drive.programs (scale P):ℕ) ∧
    P.envelope.Fits 368 (Drive.cols (scale P)) ∧ P.envelope.Fits 369 (Drive.rows (scale P)) := by
  have f := (cuts P).1
  have c := (cuts P).2
  have e := P.rounds_size.up P.lift_base
  have h : P.envelope.Fits 90 (max (Inner.dim (scale P).shape:ℝ) (dim (scale P):ℝ)) :=
    ⟨by positivity,max_le (axes P).1.upper (axes P).2.upper⟩
  have m : P.envelope.Fits 366 (max (Inner.steps (scale P).shape:ℝ) (steps (scale P):ℝ)) :=
    ⟨by positivity,max_le f.upper c.upper⟩
  have a := P.envelope.small (a := 2) (by norm_num) (by norm_num)
  have b := P.envelope.small (a := 3) (by norm_num) (by norm_num)
  have u := P.envelope.small (a := 5) (by norm_num) (by norm_num)
  unfold Drive.queries Drive.programs Drive.cols Drive.rows Drive.D Drive.M pairVariables pairConstraints
  push_cast
  exact ⟨e.times (c.times f),e.times ((c.times (P.envelope.unit.plus f)).plus
    (P.envelope.unit.plus c)),((b.times h).plus m).plus P.envelope.unit,
    ((u.times h).plus (a.times m)).plus a⟩

variable [DecidableEq J]

def run (O : Arrays.Backend) :=
  Drive.solve (scale P) (budget P) (enough P) O.oracle

theorem headline (O : Arrays.Backend) :
    let z := run P O
    let a := Drive.sizes z.log
    InCube z.val.val ∧ dp P.p (P.F₀ z.val.val) z.val.val ≤ P.ε ∧
    (a.queries:ℝ) ≤ P.bound 740 ∧ (a.programs:ℝ) ≤ P.bound 742 ∧
    a.fits (Drive.cols (scale P)) (Drive.rows (scale P)) ∧
    (Drive.cols (scale P):ℝ) ≤ P.bound 368 ∧ (Drive.rows (scale P):ℝ) ≤ P.bound 369 := by
  obtain ⟨x,h,q,l,cap⟩ := Drive.verified (scale P) (budget P) (enough P) O.oracle
  obtain ⟨q',l',m,n⟩ := resources P
  exact ⟨x,h,(Nat.cast_le.mpr q).trans (P.to_paper q'),(Nat.cast_le.mpr l).trans
    (P.to_paper l'),cap,P.to_paper m,P.to_paper n⟩

end FixedPoint.Draft.Design
