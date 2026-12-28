import FixedPoint.OneVerified
import FixedPoint.Growth

/-! Polynomial control of the walk length and both dyadic precisions.
In particular the number of mesh cells only enters through its logarithm. -/
noncomputable section
open Real
namespace FixedPoint.One
open Cost

theorem rounding_factor {x : ℝ} (hx : 0 < x) (hu : x ≤ 1) :
    1/((1/2:ℝ)^Params.degree x) ≤ 2*(1/x) := by
  have ha := Real.logb_nonneg (by norm_num : (1:ℝ) < 2) ((one_le_div hx).mpr hu)
  have hb := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
    (Nat.ceil_lt_add_one ha).le
  rw [Real.rpow_natCast,Real.rpow_add (by norm_num : (0:ℝ) < 2),
    Real.rpow_logb (by norm_num) (by norm_num) (by positivity),Real.rpow_one,mul_comm] at hb
  simpa [div_pow,Params.degree] using hb

theorem config_size (b : Base) (d g δ : ℝ) (hd : 1 ≤ d) (hp : 0 < g) (hg : g ≤ 1/2)
    (hδ : 0 < δ) (hδ' : δ ≤ 1) (bd : b.Fits 1 d) (bg : b.Fits 11 (log (1/g)))
    (bt : b.Fits 5 (log (1/δ))) :
    let k := config d g δ hd hp hg hδ hδ'
    b.Fits 52 k.N ∧ b.Fits 38 (1/k.h) := by
  let D := 16*d*(1+log (1/g))
  let β := 1/(32*D)
  let α := δ/(8*(d+D)*(d+1))
  let L := 1+log (1/α)
  let h := (1/2:ℝ)^Params.degree (β/(64*d*L))
  have d1 : 1 ≤ D := one_le_mul_of_one_le_of_one_le (by linarith)
    (le_add_of_nonneg_right bg.zero)
  have d0 : 0 < D := zero_lt_one.trans_le d1
  have dB : b.Fits 14 D :=
    ((b.small (a := 16) (by norm_num) (by norm_num)).times bd).times (b.unit.plus bg)
  have a1 : 1 ≤ 8*(d+D)*(d+1) := one_le_mul_of_one_le_of_one_le (by linarith) (by linarith)
  have aB : b.Fits 19 (log (1/α)) :=
    bt.logInv ((((b.small (a := 8) (by norm_num) (by norm_num)).times
      (bd.plus dB)).times (bd.plus b.unit)).ln a1) hδ (by linarith)
  have lB : b.Fits 20 L := b.unit.plus aB
  have l1 : 1 ≤ L := le_add_of_nonneg_right aB.zero
  have g0 : 0 < β := by unfold β;positivity
  have g1 : β ≤ 1 := (div_le_one (by positivity : 0 < 32*D)).mpr (by linarith)
  have m1 : 1 ≤ 64*d*L := one_le_mul_of_one_le_of_one_le (by linarith) l1
  have c := rounding_factor (show 0 < β/(64*d*L) by positivity)
    ((div_le_one (by positivity)).mpr (g1.trans m1))
  have q := (b.small (a := 2) (by norm_num) (by norm_num)).times
    ((((b.small (a := 64) (by norm_num) (by norm_num)).times bd).times lB).times
      ((b.small (a := 32) (by norm_num) (by norm_num)).times dB))
  have hB : b.Fits 38 (1/h) := by
    refine q.weaken (by unfold h;positivity) (c.trans_eq ?_)
    unfold β
    field_simp
  have e := dB.times hB
  rw [← mul_div_assoc,mul_one] at e
  exact ⟨e.floor,hB⟩

namespace Input
variable {J : Type} [Fintype J] [Nonempty J] (P : Input J)

omit [Nonempty J] in
theorem log_pos : 0 ≤ log (1/P.ε) := Real.log_nonneg ((one_le_div P.pos).mpr P.small)

def base : Base :=
  ⟨65536 + Fintype.card J + log (1/P.ε),
    by linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card J),P.log_pos]⟩

omit [Nonempty J] in
theorem dimension : P.base.Fits 1 (Fintype.card J) :=
  P.base.start (Nat.cast_nonneg _) (by dsimp [base];linarith [P.log_pos])
omit [Nonempty J] in
theorem accuracy : P.base.Fits 1 (log (1/P.ε)) :=
  P.base.start P.log_pos (by dsimp [base];linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card J)])

theorem gamma_size : P.base.Fits 3 (log (1/P.γ)) := by
  have hd : 1 ≤ (Fintype.card J:ℝ) := by exact_mod_cast Fintype.card_pos
  have h := (P.base.small (a := 8) (by norm_num) (by norm_num)).times P.dimension
  exact P.accuracy.logInv (h.ln (by linarith)) P.pos (by linarith)

omit [Nonempty J] in
theorem tau_size : P.base.Fits 2 (log (1/P.τ₀)) :=
  P.accuracy.logInv ((P.base.small (a := 2) (by norm_num) (by norm_num)).ln (by norm_num))
    P.pos (by norm_num)

theorem delta_size : P.base.Fits 5 (log (1/P.δ)) :=
  (P.gamma_size.logProd P.tau_size P.gamma.1 P.tau.1).logInv
    ((P.base.small (a := 32) (by norm_num) (by norm_num)).ln (by norm_num))
    (mul_pos P.gamma.1 P.tau.1) (by norm_num)

theorem log_mesh : P.base.Fits 9 (log P.mesh) := by
  have hd : 1 ≤ (Fintype.card J:ℝ) := by exact_mod_cast Fintype.card_pos
  have h := (P.delta_size.logInv (P.dimension.ln hd) P.delta.1 (by linarith)).degree
  rw [show P.δ/(Fintype.card J:ℝ) = P.γ*P.τ₀/(32*Fintype.card J) by unfold δ; ring] at h
  unfold mesh
  rw [Nat.cast_pow,Nat.cast_ofNat,Real.log_pow]
  exact h.times ((P.base.small (a := 2) (by norm_num) (by norm_num)).ln (by norm_num))

theorem rounds : P.base.Fits 12 (limit (Fintype.card J) P.mesh) := by
  have hg : 0 < gain := by linarith [gain_bound]
  have h := (P.dimension.times P.log_mesh).times (P.base.small (one_div_pos.mpr hg).le
    ((div_le_iff₀ hg).mpr (by linarith [gain_bound])))
  rw [← mul_div_assoc,mul_one] at h
  exact h.floor.succ

def gap := P.γ/(2*P.mesh)
theorem gap_size : P.base.Fits 11 (log (1/P.gap)) := by
  have hm : 0 < (P.mesh:ℝ) := by exact_mod_cast NeZero.pos P.mesh
  have he := ((P.base.small (a := 2) (by norm_num) (by norm_num)).ln (by norm_num)).plus P.log_mesh
  rw [←Real.log_mul (by norm_num) hm.ne'] at he
  exact P.gamma_size.logInv he P.gamma.1 (by positivity)

theorem inner (p : J → Law (Fin P.mesh)) :
    P.base.Fits 52 (P.settings p).N ∧ P.base.Fits 38 (1/(P.settings p).h) :=
  config_size P.base _ _ _ _ _ _ _ _ P.dimension P.gap_size P.delta_size
def innerLimit := (P.settings (fun _ => uniform P.mesh)).N
def precision := min (P.gap*(P.settings (fun _ => uniform P.mesh)).h/8) (P.δ/8)
def queries := limit (Fintype.card J) P.mesh * (P.innerLimit * (2*Fintype.card J *
  (Fintype.card J+1)) + (Fintype.card J+1))

theorem same_limits (p : J → Law (Fin P.mesh)) :
    (P.settings p).N = P.innerLimit ∧
      min ((transformed P.discounted p).g*(P.settings p).h/8) (P.δ/8) = P.precision :=
  ⟨rfl,rfl⟩

theorem query_size : P.base.Fits 69 P.queries := by
  have hn : P.base.Fits 52 P.innerLimit := (P.inner _).1
  have hd := P.dimension.plus P.base.unit
  have h2 := P.base.small (a := 2) (by norm_num) (by norm_num)
  unfold queries
  push_cast
  exact P.rounds.times ((hn.times ((h2.times P.dimension).times hd)).plus hd)

theorem log_precision : P.base.Fits 40 (log (1/P.precision)) := by
  let p := fun (_ : J) => uniform P.mesh
  let k := P.settings p
  have hg : 0 < P.gap := (transformed P.discounted p).pos
  have h8 := (P.base.small (a := 8) (by norm_num) (by norm_num)).ln (by norm_num)
  have hh := (P.inner p).2.ln ((one_le_div k.pos).mpr k.le)
  have e := (P.gap_size.logProd hh hg k.pos).logInv h8 (mul_pos hg k.pos) (by norm_num)
  have f := P.delta_size.logInv h8 P.delta.1 (by norm_num)
  unfold precision
  rcases le_total (P.gap*k.h/8) (P.δ/8) with h|h
  · rw [min_eq_left h];exact e
  · rw [min_eq_right h];exact f.relax (by decide)

theorem precisions :
    P.base.Fits 43 (bits (Fintype.card J) P.precision) ∧
    P.base.Fits 6 (bits (Fintype.card J) (P.τ₀/4)) := by
  have hd : 1 ≤ (Fintype.card J:ℝ) := by exact_mod_cast Fintype.card_pos
  have h4 := P.base.small (a := 4) (by norm_num) (by norm_num)
  have h := (h4.times P.dimension).ln (by linarith)
  have hp : 0 < P.precision := by
    have hg : 0 < P.gap := (transformed P.discounted (fun _ => uniform P.mesh)).pos
    exact lt_min (div_pos (mul_pos hg (P.settings _).pos) (by norm_num))
      (div_pos P.delta.1 (by norm_num))
  exact ⟨(P.log_precision.logInv h hp (by linarith)).degree,
    ((P.tau_size.logInv (h4.ln (by norm_num)) P.tau.1 (by norm_num)).logInv h
      (div_pos P.tau.1 (by norm_num)) (by linarith)).degree⟩

end Input

variable {J : Type} [Fintype J] [DecidableEq J]
theorem Walk.pool_size {G : Map J} {δ h β t : ℝ} {o : Oracle G h δ} {n : ℕ}
    {c : Cloud J} (w : Walk o β n t c) :
    Fintype.card (Sign J × c.A) ≤ 2*Fintype.card J*(Fintype.card J+1) := by
  have hs : Fintype.card c.A ≤ Fintype.card J+1 := by
    cases w with
    | start => simp [initial]
    | step _ _ _ _ _ _ _ _ card _ => exact card
  rw [Fintype.card_prod,show Fintype.card (Sign J) = 2*Fintype.card J by
    simp [Sign,mul_comm]]
  exact Nat.mul_le_mul_left _ hs

variable [Nonempty J] {P : Input J}
theorem Evaluator.costed (a : Evaluator P) :
    ∃ n ≤ limit (Fintype.card J) P.mesh, ∃ x,
      Execution P.discounted P.τ₀ a.uses (fun _ => uniform P.mesh) n x ∧
      Dyadic x ∧ InCube x ∧ dist₁ (P.F x) x ≤ P.ε ∧
      (P.queries:ℝ) ≤ P.base.x^69 ∧ (bits (Fintype.card J) P.precision:ℝ) ≤ P.base.x^43 ∧
      (bits (Fintype.card J) (P.τ₀/4):ℝ) ≤ P.base.x^6 := by
  obtain ⟨n,hn,x,run,dy,hx,res⟩ := a.solve
  exact ⟨n,hn,x,run,dy,hx,res,P.query_size.upper,P.precisions.1.upper,P.precisions.2.upper⟩

end FixedPoint.One
