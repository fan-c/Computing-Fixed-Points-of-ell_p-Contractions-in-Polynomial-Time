import FixedPoint.DegreeBounds

/-! The two EAH budgets, including the padded response and LP sizes. -/
noncomputable section
open Real
namespace FixedPoint
namespace Cost
open EAH
theorem calls {b : Base} {ζ : ℝ} {n : ℕ} (hn : 0 < n)
    (h : b.Fits 90 n) (hζ : 0 < ζ) (z : b.Fits 6 (log (1/ζ))) :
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

end Cost

namespace Problem
variable {J : Type} [Fintype J] [Nonempty J] (P : Problem J)

def nf := Fintype.card J * (2*P.S+1)
def outerDim := 2 * Fintype.card J * (Fintype.card J * P.nc * (2*P.S+1))
def Nf := EAH.calls P.nf P.ζ
def Nc := EAH.calls P.outerDim P.ζ
def queries := P.budget*P.Nc*P.Nf
def programs := P.budget*(1+P.Nc)
def constraints := 2*max P.nf P.outerDim + max P.Nf P.Nc

theorem nc_pos : 0 < P.nc := by
  apply Nat.le_floor
  rw [Nat.cast_one]
  exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (by norm_num) P.H_one) (by linarith [P.B_four]))
    (by linarith [P.K_four])

theorem dimensions :
    P.envelope.Fits 90 P.nf ∧ P.envelope.Fits 90 P.outerDim := by
  unfold nf outerDim
  push_cast
  have h2 := P.envelope.small (a := 2) (by norm_num) (by norm_num)
  have hd := P.constants.2.1.up P.lift_base
  have e := (h2.times (P.S_size.up P.lift_base)).plus P.envelope.unit
  exact ⟨(hd.times e).relax (by decide),
    ((h2.times hd).times ((hd.times P.nc_size).times e)).relax (by decide)⟩

theorem calls_size : P.envelope.Fits 366 P.Nf ∧ P.envelope.Fits 366 P.Nc := by
  have hd := Fintype.card_pos (α := J)
  have hn := P.nc_pos
  exact ⟨Cost.calls (by unfold nf;positivity) P.dimensions.1 P.zeta_pos
    (P.zeta_size.up P.lift_base),Cost.calls (by unfold outerDim;positivity) P.dimensions.2
      P.zeta_pos (P.zeta_size.up P.lift_base)⟩

theorem query_size : P.envelope.Fits 740 P.queries := by
  unfold queries
  push_cast
  exact ((P.rounds_size.up P.lift_base).times P.calls_size.2).times P.calls_size.1

theorem program_size : P.envelope.Fits 375 P.programs := by
  unfold programs
  push_cast
  exact (P.rounds_size.up P.lift_base).times (P.envelope.unit.plus P.calls_size.2)

theorem row_size : P.envelope.Fits 367 P.constraints := by
  have hd : P.envelope.Fits 90 (max (P.nf:ℝ) (P.outerDim:ℝ)) :=
    ⟨by positivity,max_le P.dimensions.1.upper P.dimensions.2.upper⟩
  have hc : P.envelope.Fits 366 (max (P.Nf:ℝ) (P.Nc:ℝ)) :=
    ⟨by positivity,max_le P.calls_size.1.upper P.calls_size.2.upper⟩
  unfold constraints
  push_cast
  exact ((P.envelope.small (a := 2) (by norm_num) (by norm_num)).times hd).plus hc

/-- The estimates use an absolute exponent. They apply to all schedules
with the stated nested call limits, including partially filled final calls. -/
theorem costs {t : ℕ} (ht : t ≤ P.budget) (outer : Fin t → ℕ)
    (inner : ∀ i, Fin (outer i) → ℕ)
    (ho : ∀ i, outer i ≤ P.Nc) (hi : ∀ i j, inner i j ≤ P.Nf) :
    (∑ i, ∑ j, inner i j) ≤ P.queries ∧ (∑ i, (1 + outer i)) ≤ P.programs ∧
    (P.queries:ℝ) ≤ P.base.x ^ ((740:ℝ)*max 1 (1/(P.p-1))) ∧
    (P.programs:ℝ) ≤ P.envelope.x^375 ∧ (P.constraints:ℝ) ≤ P.envelope.x^367 := by
  have c := Params.query_count outer inner ho hi
  refine ⟨c.1.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ ht)),
    c.2.trans (Nat.mul_le_mul_right _ ht),?_,P.program_size.upper,P.row_size.upper⟩
  rw [mul_comm,show (740:ℝ) = ((740:ℕ):ℝ) by norm_num,
    Real.rpow_mul_natCast P.base.pos.le]
  exact P.query_size.upper

end Problem
end FixedPoint
