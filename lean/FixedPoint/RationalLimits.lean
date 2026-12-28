import FixedPoint.RationalParameters

noncomputable section
open Real
namespace FixedPoint.RatGame.Design
open Cost EAH View
variable {J : Type} [Fintype J] [Nonempty J] (P : Data J)

open Draft (Shape)

theorem mu_size : P.toProblem.base.Fits 5 (log (1/P.μ)) := by
  obtain ⟨_,_,p,e,_⟩ := P.constants
  have hp := P.hε
  have a := P.gamma_size.logInv
    ((P.toProblem.base.small (a := 2) (by norm_num) (by norm_num)).ln (by norm_num)) P.gamma_pos (by norm_num)
  have he := e.logInv ((P.toProblem.base.small (a := 8) (by norm_num) (by norm_num)).ln
    (by norm_num)) hp (by norm_num)
  have z := he.logPow p.ceil (by positivity)
  rw [Real.rpow_natCast] at z
  exact a.logProd z (half_pos P.gamma_pos) (by positivity)

theorem z_size : P.toProblem.base.Fits 6 (log (1/P.z)) :=
  (mu_size P).logInv (((P.toProblem.base.small (a := 8) (by norm_num) (by norm_num)).times
    P.constants.2.1).ln (by linarith [Problem.d_one (J := J)]))
    P.mu_pos (by linarith [Problem.d_one (J := J)])

theorem fee_size : P.toProblem.base.Fits 7 (log (1/P.fee)) :=
  (z_size P).logInv ((P.toProblem.base.small (a := 2) (by norm_num) (by norm_num)).ln (by norm_num))
    P.z_pos (by norm_num)

theorem oracle_bits : P.toProblem.base.Fits 8 P.bits := by
  have v := (P.toProblem.base.small (a := 16) (by norm_num) (by norm_num)).times (P.constants.2.1.pow 2)
  have g := Problem.d_one (J := J)
  have e := (mu_size P).logInv (v.ln (by nlinarith)) P.mu_pos (by positivity)
  rw [div_div_eq_mul_div,one_mul (16*(Fintype.card J:ℝ)^2)] at e
  exact e.log₂.ceil

theorem rounds_size : P.toProblem.base.Fits 10 P.rounds := by
  have a := ((P.toProblem.base.small (a := 64) (by norm_num) (by norm_num)).times P.constants.2.1).times
    P.rho_size.degree
  apply Cost.Base.Fits.succ
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat]
  exact a

theorem bits_size : P.toProblem.base.Fits 11 (bits P) := by
  have p := P.constants.2.2.1
  have r := P.constants.2.2.2.2
  have four := P.toProblem.base.small (a := 4) (by norm_num) (by norm_num)
  have ht : P.toProblem.base.Fits 1 (1/P.tau) := by
    rw [P.inv_tau]
    exact ⟨zero_le_one.trans (le_max_left _ _),max_le (P.toProblem.base.unit.relax (by decide)).upper r.upper⟩
  have hp := P.pp
  have e := (z_size P).logInv ((four.times p).ln (by linarith [P.hp])) P.z_pos (by positivity)
  rw [div_div_eq_mul_div,one_mul] at e
  have u := e.log₂.ceil.times ht
  rw [← mul_div_assoc,mul_one] at u
  exact u.ceil

theorem log_h : P.toProblem.base.Fits 11 (log (1/h P)) := by
  rw [h,one_div,Real.log_inv,Real.log_pow,one_div,Real.log_inv, mul_neg,neg_neg]
  exact (bits_size P).weaken (mul_nonneg (by positivity) (log_pos (by norm_num)).le)
    (mul_le_of_le_one_right (by positivity) (by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]))

theorem k_size : P.toProblem.base.Fits 14 (k P) := by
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
  have t := (log_h P).times ((P.toProblem.base.small (a := 8) (by norm_num) (by norm_num)).times
    P.constants.2.2.1)
  apply Cost.Base.Fits.ceil
  apply t.weaken (div_nonneg (log_h P).zero (log_pos hq).le)
  rw [div_le_iff₀ (log_pos hq)]
  linarith [mul_le_mul_of_nonneg_left low (log_h P).zero]

theorem degree_size : P.toProblem.base.Fits 9 (shape P).n :=
  ((z_size P).logInv ((P.toProblem.base.small (a := 4) (by norm_num) (by norm_num)).ln (by norm_num))
    P.z_pos (by norm_num)).degree


theorem S_size : P.toProblem.base.Fits 26 (S P) := by
  unfold S Shape.Key Shape.Tag
  rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin,
    Fintype.card_option,Fintype.card_fin,Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat]
  exact ((P.toProblem.base.small (a := 2) (by norm_num) (by norm_num)).times (k_size P).succ).times
    (degree_size P).succ

theorem width_size : P.toProblem.base.Fits 12 (width P) := by
  have c := (fee_size P).degree.times P.constants.2.2.2.2
  rw [← mul_div_assoc,mul_one] at c
  exact P.toProblem.base.unit.plus c.ceil

theorem L_size : P.toProblem.base.Fits 43 (L P) :=
  ((((P.toProblem.base.small (a := 96) (by norm_num) (by norm_num)).times (P.constants.2.1.pow 3)).times
    (S_size P)).times (width_size P)).ceil

theorem R_size : P.envelope.Fits 48 (R P) := by
  have b := ((P.toProblem.base.small (a := 192) (by norm_num) (by norm_num)).times
    (P.constants.2.1.pow 2)).times (L_size P)
  have d := Problem.d_one (J := J)
  have e : 1 < V P := by
    have l : 1 ≤ (L P:ℝ) := by linarith [(lower P).2.2]
    exact (show 1 < 192*(Fintype.card J:ℝ)^2 by nlinarith).trans_le
      (le_mul_of_one_le_right (by positivity) l)
  have g := ((P.toProblem.base.small (a := 2) (by norm_num) (by norm_num)).times b).raise P.constants.2.2.2.2.zero
  have h := (P.envelope.small (a := 2) (by norm_num) (by norm_num)).times g
  apply h.weaken (Nat.cast_nonneg _)
  rw [R,Nat.cast_pow,Nat.cast_ofNat]
  exact (dyadic e (sub_pos.mpr P.hp)).2

end FixedPoint.RatGame.Design
