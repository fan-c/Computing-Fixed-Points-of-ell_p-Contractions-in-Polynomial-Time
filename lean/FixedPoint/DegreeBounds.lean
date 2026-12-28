import FixedPoint.Growth

/-! Dependence on p and the requested accuracy. The only enlargement of
the polynomial base is the power max(1,1/(p-1)) in the scale factor. -/
noncomputable section
open Real
namespace FixedPoint.Problem
open Cost
variable {J : Type} [Fintype J] [Nonempty J] (P : Problem J)

omit [Nonempty J] in
theorem nonneg_log : 0 ≤ log (1/P.ε) :=
  Real.log_nonneg ((one_le_div P.hε).mpr P.hε1)

def base : Base :=
  ⟨65536 + 1/gain + Fintype.card J + P.p + log (1/P.ε) + 1/(P.p-1),
    by linarith [one_div_pos.mpr gain_pos,Nat.cast_nonneg (α := ℝ) (Fintype.card J),
      P.hp,P.nonneg_log,one_div_pos.mpr (sub_pos.mpr P.hp)]⟩
def envelope := P.base.stretch (1/(P.p-1))

omit [Nonempty J] in
theorem constants :
    P.base.Fits 1 (1/gain) ∧ P.base.Fits 1 (Fintype.card J) ∧ P.base.Fits 1 P.p ∧
    P.base.Fits 1 (log (1/P.ε)) ∧ P.base.Fits 1 (1/(P.p-1)) := by
  have hd := Nat.cast_nonneg (α := ℝ) (Fintype.card J)
  have hp := P.hp
  have hl := P.nonneg_log
  have hg := one_div_pos.mpr gain_pos
  have hr := one_div_pos.mpr (sub_pos.mpr P.hp)
  refine ⟨P.base.start hg.le ?_,P.base.start hd ?_,P.base.start (by linarith) ?_,
    P.base.start hl ?_,P.base.start hr.le ?_⟩ <;> dsimp [base] <;> linarith

omit [Nonempty J] in
theorem lift_base : P.base.x ≤ P.envelope.x := P.base.larger _

theorem d_one : 1 ≤ (Fintype.card J:ℝ) := by exact_mod_cast Fintype.card_pos

theorem gamma_size : P.base.Fits 3 (log (1/P.γ)) := by
  have hd := d_one (J := J)
  have h := (P.base.small (a := 8) (by norm_num) (by norm_num)).times P.constants.2.1
  exact P.constants.2.2.2.1.logInv (h.ln (by linarith)) P.hε (by linarith)

theorem rho_size : P.base.Fits 5 (log (1/P.ρ)) := by
  have hd := d_one (J := J)
  have h := (P.base.small (a := 1024) (by norm_num) (by norm_num)).times P.constants.2.1
  exact (P.gamma_size.logProd P.constants.2.2.2.1 P.gamma_pos P.hε).logInv
    (h.ln (by linarith)) (mul_pos P.gamma_pos P.hε) (by linarith)

theorem rounds_size : P.base.Fits 8 P.budget := by
  have h := (P.constants.2.1.times P.rho_size).times P.constants.1
  rw [← mul_div_assoc,mul_one] at h
  exact h.floor.succ

theorem zeta_size : P.base.Fits 6 (log (1/P.ζ)) := by
  obtain ⟨_,d,p,e,_⟩ := P.constants
  have hd := d_one (J := J)
  have h8 := P.base.small (a := 8) (by norm_num) (by norm_num)
  have h16 := P.base.small (a := 16) (by norm_num) (by norm_num)
  have h256 := P.base.small (a := 256) (by norm_num) (by norm_num)
  have he := e.logInv (h8.ln (by norm_num)) P.hε (by norm_num)
  have hp := P.hε
  have h := P.gamma_size.logProd (he.logPow p (by positivity)) P.gamma_pos (by positivity)
  have hg := P.gamma_pos
  have hm := h.logInv (h16.ln (by norm_num)) (by positivity) (by norm_num)
  exact hm.logInv ((h256.times d).ln (by linarith)) P.M_pos (by linarith)

omit [Nonempty J] in
theorem B_size : P.base.Fits 3 P.B :=
  ((P.base.small (by norm_num) (by norm_num)).times P.constants.2.2.1).ceil

theorem S_size : P.base.Fits 8 (P.S:ℝ) := P.zeta_size.degree

theorem H_size : P.base.Fits 10 (P.H:ℝ) := by
  have h := P.zeta_size.log₂.times P.constants.2.2.2.2
  rw [←mul_div_assoc,mul_one] at h
  exact (((P.B_size.ln (by linarith [P.B_four])).log₂).plus h).ceil

theorem L_size : P.base.Fits 25 P.L :=
  (((((P.base.small (a := 256) (by norm_num) (by norm_num)).times
    (P.constants.2.1.pow 3)).times P.H_size).times P.B_size).times P.S_size)

theorem factor_size : P.envelope.Fits 52 (P.factor:ℝ) :=
  (((P.base.small (a := 16) (by norm_num) (by norm_num)).times
    (P.L_size.pow 2)).raise P.constants.2.2.2.2.zero).ceil

theorem K_size : P.envelope.Fits 55 P.K := (P.B_size.up P.lift_base).times P.factor_size
theorem N_size : P.envelope.Fits 80 P.N := (P.L_size.up P.lift_base).times P.K_size

theorem nc_size : P.envelope.Fits 69 (P.nc:ℝ) :=
  ((((P.envelope.small (a := 5) (by norm_num) (by norm_num)).times
    (P.H_size.up P.lift_base)).times (P.B_size.up P.lift_base)).times P.K_size).floor

theorem ne_size : P.envelope.Fits 94 (P.ne:ℝ) :=
  ((((P.envelope.small (a := 8) (by norm_num) (by norm_num)).times
    (P.H_size.up P.lift_base)).times (P.B_size.up P.lift_base)).times P.N_size).floor

end FixedPoint.Problem
