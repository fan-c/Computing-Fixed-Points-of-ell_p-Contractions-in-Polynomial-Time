import FixedPoint.SignedResources
import FixedPoint.Profiles

noncomputable section
open Finset Real
namespace FixedPoint.One.Paper

/-- Parameters of the ℓ₁ paper (steps, zeta, schedule) at W = 1/8.
The accuracy range follows from the outer discount. -/
structure Plan where
  d : ℝ
  δ : ℝ
  nat : ∃ n : ℕ, d = n
  dim : 1 ≤ d
  pos : 0 < δ
  small : δ ≤ 1/64

namespace Plan
variable (a : Plan)

def Λ := ⌈logb 2 (2*a.d/a.δ)⌉₊
def h := (1/8:ℝ)^2 / (256*a.d^2*(a.Λ:ℝ)^2)
def K := 32768*⌊a.d⌋₊^3*a.Λ^3
def D := a.d+a.K*a.h
def ζ := a.δ / (4*(a.d+1)*a.D)
def β := (1/8:ℝ)/(8*a.d*a.Λ)
def q := 1+a.β
def η := log a.q/a.h
def time (k : ℕ) := 1-(1-a.h/(2*a.d))^k

theorem dp : 0 < a.d := zero_lt_one.trans_le a.dim

theorem logscale :
    log (2*a.d/a.δ) ≤ (a.Λ:ℝ) ∧ (a.Λ:ℝ) ≤ 2*log (2*a.d/a.δ)+1 := by
  have q : 1 < 2*a.d/a.δ := (lt_div_iff₀ a.pos).mpr (by linarith [a.small,a.dim])
  have lo : 1/2 ≤ log 2 := by have := gain_bound;unfold gain at this;linarith
  have hi := Real.log_le_sub_one_of_pos (by norm_num : 0 < (2:ℝ))
  have h := Real.log_pos q
  have p : 0 < log 2 := by linarith
  unfold Λ Real.logb
  refine ⟨le_trans ?_ (Nat.le_ceil _),(Nat.ceil_lt_add_one (by positivity)).le.trans ?_⟩
  · exact (le_div_iff₀ p).mpr (by nlinarith)
  · gcongr
    exact (div_le_iff₀ p).mpr (by nlinarith)

theorem logs : 1 ≤ (a.Λ:ℝ) ∧ (a.Λ:ℝ) ≤ 4*a.d/a.δ := by
  have q : 1 < 2*a.d/a.δ := (lt_div_iff₀ a.pos).mpr (by linarith [a.small,a.dim])
  constructor
  · have e : 0 < (a.Λ:ℝ) := (Real.log_pos q).trans_le a.logscale.1
    exact_mod_cast (Nat.cast_pos.mp e : 0 < a.Λ)
  · rw [show 4*a.d/a.δ = 2*(2*a.d/a.δ) by ring]
    linarith [a.logscale.2,Real.log_le_sub_one_of_pos (zero_lt_one.trans q)]

theorem step : 0 < a.h ∧ a.h ≤ 1/32 := by
  have d := a.dp
  have l := a.logs.1
  unfold h
  refine ⟨by positivity,(div_le_iff₀ (by positivity)).mpr ?_⟩
  have w := one_le_mul_of_one_le_of_one_le (one_le_pow₀ a.dim (n := 2))
    (one_le_pow₀ l (n := 2))
  linarith

theorem exact_ticks : a.K*a.h = 2*a.d*a.Λ := by
  have d := a.dp
  have l := zero_lt_one.trans_le a.logs.1
  have i : (⌊a.d⌋₊:ℝ) = a.d := by obtain ⟨n,e⟩ := a.nat;rw [e,Nat.floor_natCast]
  unfold K h
  push_cast
  rw [i]
  field_simp
  ring

theorem ticks : 2*a.d*a.Λ ≤ a.K*a.h ∧ a.K*a.h ≤ 3*a.d*a.Λ := by
  rw [a.exact_ticks]
  constructor
  · exact le_rfl
  · linarith [one_le_mul_of_one_le_of_one_le a.dim a.logs.1]

theorem count : 64*a.d*a.Λ ≤ (a.K:ℝ) := by
  linarith [a.ticks.1,mul_le_mul_of_nonneg_left a.step.2 (Nat.cast_nonneg a.K : 0 ≤ (a.K:ℝ))]

theorem kp : 0 < (a.K:ℝ) := by
  linarith [a.count,one_le_mul_of_one_le_of_one_le a.dim a.logs.1]

theorem diameter : 1 ≤ a.D ∧ a.D ≤ 4*a.d*a.Λ := by
  unfold D
  constructor
  · linarith [a.dim,mul_pos a.kp a.step.1]
  · linarith [a.ticks.2,mul_le_mul_of_nonneg_left a.logs.1 a.dp.le]

theorem cutoff : 0 < a.ζ ∧ (a.d+1)*a.ζ*a.D = a.δ/4 ∧ (a.d+1)*a.ζ ≤ 1/2 := by
  have d := a.dp
  have D := a.diameter.1
  have t := a.pos
  have h : 0 < a.ζ := by unfold ζ;positivity
  have e : (a.d+1)*a.ζ*a.D = a.δ/4 := by
    have e : 0 < a.D := by linarith
    unfold ζ
    field_simp
  exact ⟨h,e,by linarith [a.small,mul_le_mul_of_nonneg_left D (show 0 ≤ (a.d+1)*a.ζ by positivity)]⟩

theorem loss : 0 < log (1/a.ζ) ∧ log (1/a.ζ) ≤ 4*a.Λ := by
  have d := a.dp
  have t := a.pos
  have p := a.cutoff.1
  have r := a.diameter.1
  have y : 1 < 1/a.ζ := (one_lt_div p).mpr (by nlinarith [a.cutoff.2.2])
  have z : 1/a.ζ ≤ (2*a.d/a.δ)^4 := by
    calc
      _ = 4*(a.d+1)*a.D/a.δ := by rw [ζ,one_div,inv_div]
      _ ≤ 4*(2*a.d)*(4*a.d*(4*a.d/a.δ))/a.δ := by
        gcongr
        · linarith [a.dim]
        · exact a.diameter.2.trans (by gcongr; exact a.logs.2)
      _ ≤ _ := by
        have e : 8*a.δ^2 ≤ a.d := by nlinarith [a.small,a.dim]
        field_simp
        nlinarith [mul_le_mul_of_nonneg_left e (pow_pos d 3).le]
  have x := Real.log_le_log (zero_lt_one.trans y) z
  rw [Real.log_pow] at x
  norm_num only [Nat.cast_ofNat] at x
  exact ⟨Real.log_pos y,by linarith [a.logscale.1]⟩

theorem beta : 0 < a.β ∧ a.β ≤ 1 ∧ a.β^2=4*a.h := by
  have d := a.dp
  have l := zero_lt_one.trans_le a.logs.1
  unfold β h
  refine ⟨by positivity,(div_le_one (by positivity)).mpr ?_,?_⟩
  · linarith [one_le_mul_of_one_le_of_one_le a.dim a.logs.1]
  · ring

theorem slope : a.β/2 ≤ log a.q := by
  have b := a.beta.1
  have u : 0 < a.q := by unfold q; positivity
  have g := Real.log_le_sub_one_of_pos (inv_pos.mpr u)
  rw [Real.log_inv,← one_div,div_sub_one u.ne',le_div_iff₀ u] at g
  apply le_of_mul_le_mul_right _ u
  unfold q at *
  nlinarith [a.beta.2.1]

theorem eta : 0 < a.η :=
  div_pos ((half_pos a.beta.1).trans_le a.slope) a.step.1

theorem width : (a.K:ℝ)*a.β^2 + 2*a.d*log (1/a.ζ) ≤ a.η*(1/8) := by
  have d := a.dp
  have l := zero_lt_one.trans_le a.logs.1
  have e : 16*a.d*a.Λ*a.h = a.β/2*(1/8) := by
    unfold h β
    field_simp
    ring
  calc
    _ ≤ 16*a.d*a.Λ := by
      rw [a.beta.2.2]
      linarith [a.exact_ticks,mul_le_mul_of_nonneg_left a.loss.2 d.le]
    _ ≤ _ := by
      unfold η
      rw [div_mul_eq_mul_div,le_div_iff₀ a.step.1,e]
      exact mul_le_mul_of_nonneg_right a.slope (by norm_num)

theorem advance (n : ℕ) :
    0 ≤ a.time n ∧ a.time n ≤ a.time (n+1) ∧ a.time (n+1) ≤ 1 ∧
    a.d*(a.time (n+1)-a.time n) ≤ a.h*(1-a.time (n+1)) := by
  have d := a.dp
  have r := div_pos a.step.1 (show 0 < 2*a.d by positivity)
  have b : 1/2 ≤ 1-a.h/(2*a.d) := by
    have : a.h/(2*a.d) ≤ 1/2 := (div_le_iff₀ (by positivity)).mpr (by linarith [a.dim,a.step.2])
    linarith
  have x : 0 ≤ 1-a.h/(2*a.d) := by linarith
  have y := pow_nonneg x n
  have i : a.d*(a.time (n+1)-a.time n) = a.h*(1-a.h/(2*a.d))^n/2 := by
    rw [time,time,pow_succ]
    field_simp
    ring
  refine ⟨sub_nonneg.mpr (pow_le_one₀ x (by linarith) : (1-a.h/(2*a.d))^n ≤ 1),
    sub_nonneg.mp (nonneg_of_mul_nonneg_right (i.ge.trans' (by have := a.step.1;positivity)) d),
    sub_le_self _ (pow_nonneg x _),?_⟩
  rw [i,time,pow_succ,sub_sub_cancel]
  linarith [mul_le_mul_of_nonneg_left b (mul_nonneg a.step.1.le y)]

theorem finalGap : (1-a.time a.K)*a.d ≤ a.δ/2 := by
  have d := a.dp
  have x : 0 ≤ 1-a.h/(2*a.d) := sub_nonneg.mpr
    ((div_le_one (by positivity)).mpr (by linarith [a.dim,a.step.2]))
  have h : 1-a.h/(2*a.d) ≤ rexp (-(a.h/(2*a.d))) := by linarith [Real.add_one_le_exp (-(a.h/(2*a.d)))]
  have e : log (2*a.d/a.δ) ≤ (a.K:ℝ)*(a.h/(2*a.d)) := by
    apply (a.logscale.1).trans
    rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
    linarith [a.ticks.1]
  have t := a.pos
  rw [time,sub_sub_cancel]
  apply (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ x h a.K) d.le).trans
  rw [← Real.exp_nat_mul]
  apply (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
    (show (a.K:ℝ)* -(a.h/(2*a.d)) ≤ -log (2*a.d/a.δ) by linarith)) d.le).trans_eq
  rw [Real.exp_neg,Real.exp_log (by positivity)]
  field_simp

end Plan

end FixedPoint.One.Paper
