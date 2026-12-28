import FixedPoint.RationalLimits

noncomputable section
open Real
namespace FixedPoint.RatGame.Design
open Cost EAH View
variable {J : Type} [Fintype J] [Nonempty J] (P : Data J)

theorem calls {b : Base} {ζ : ℝ} {n : ℕ} (hn : 0 < n)
    (h : b.Fits 90 n) (hζ : 0 < ζ) (z : b.Fits 7 (log (1/ζ))) :
    b.Fits 366 (EAH.calls n ζ) := by
  have h1 : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hp : 0 < (n:ℝ) := by positivity
  have sq : 1 ≤ Real.sqrt n := Real.one_le_sqrt.mpr h1
  have hs := h.weaken (Real.sqrt_nonneg n) (by nlinarith [Real.sq_sqrt hp.le])
  have h12 := b.small (a := 12) (by norm_num) (by norm_num)
  have hx : 1 ≤ 12*(n:ℝ)*Real.sqrt n :=
    one_le_mul_of_one_le_of_one_le (by linarith) sq
  have ha := ((h12.times h).times hs).ln hx
  have he := z.plus ha
  rw [← Real.log_mul (by positivity : (1:ℝ)/ζ ≠ 0) (by positivity),
      one_div, inv_mul_eq_div,← EAH.ratio] at he
  have h₂ := b.small (a := 2) (by norm_num) (by norm_num)
  have hn' := h.plus b.unit
  exact ((((h₂.times h).times hn').times he).ceil.succ)

theorem mark_bound : P.envelope.Fits 61 (Fintype.card (scale P).Mark) :=
  (((P.envelope.small (a := 4) (by norm_num) (by norm_num)).times (R_size P)).times
    ((width_size P).up P.lift_base)).weaken (Nat.cast_nonneg _) (mark_size P)

theorem N_size : P.envelope.Fits 91 (scale P).N := by
  change P.envelope.Fits 91 (↑(L P*R P:ℕ):ℝ)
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
  ⟨calls Fintype.card_pos (axes P).1 P.fp ((fee_size P).up P.lift_base),
    calls Fintype.card_pos (axes P).2 P.fp ((fee_size P).up P.lift_base)⟩

theorem resources : P.envelope.Fits 742 (P.rounds*Drive.queries (scale P):ℕ) ∧
    P.envelope.Fits 744 (P.rounds*Drive.programs (scale P):ℕ) ∧
    P.envelope.Fits 368 (Drive.cols (scale P)) ∧ P.envelope.Fits 369 (Drive.rows (scale P)) := by
  have f := (cuts P).1
  have c := (cuts P).2
  have e := (rounds_size P).up P.lift_base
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

def run (O : Engine) :=
  Drive.solve (scale P) (budget P) (enough P) O

theorem headline (O : Engine) :
    let z := run P O
    let a := Drive.sizes z.log
    InCube z.val.val ∧ dp P.p (P.F₀ z.val.val) z.val.val ≤ P.ε ∧
    (a.queries:ℝ) ≤ P.bound 742 ∧ (a.programs:ℝ) ≤ P.bound 744 ∧
    a.fits (Drive.cols (scale P)) (Drive.rows (scale P)) ∧
    (Drive.cols (scale P):ℝ) ≤ P.bound 368 ∧ (Drive.rows (scale P):ℝ) ≤ P.bound 369 := by
  obtain ⟨x,h,q,l,cap⟩ := Drive.verified (scale P) (budget P) (enough P) O
  obtain ⟨q',l',m,n⟩ := resources P
  exact ⟨x,h,(Nat.cast_le.mpr q).trans (P.to_paper q'),(Nat.cast_le.mpr l).trans
    (P.to_paper l'),cap,P.to_paper m,P.to_paper n⟩

end FixedPoint.RatGame.Design
