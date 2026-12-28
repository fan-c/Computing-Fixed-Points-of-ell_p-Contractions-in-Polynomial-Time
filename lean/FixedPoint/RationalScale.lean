import FixedPoint.RationalController

noncomputable section
open Finset Real
namespace FixedPoint.RatGame.Design

variable {v r : ℝ}

def depth (v r : ℝ) := ⌈(⌈logb 2 v⌉₊:ℝ)/r⌉₊

theorem dyadic (hv : 1 < v) (hr : 0 < r) :
    v ≤ ((2:ℝ)^depth v r)^r ∧ (2:ℝ)^depth v r ≤ 2*(2*v)^(1/r:ℝ) := by
  have p := zero_lt_one.trans hv
  have h := Real.logb_pos (by norm_num : (1:ℝ)<2) hv
  have a := (Real.logb_le_iff_le_rpow (by norm_num : (1:ℝ)<2) p).mp (Nat.le_ceil _)
  have b := (div_le_iff₀ hr).mp (Nat.le_ceil ((⌈logb 2 v⌉₊:ℝ)/r))
  have u := Nat.ceil_lt_add_one h.le
  have e := Nat.ceil_lt_add_one (by positivity : (0:ℝ) ≤ (⌈logb 2 v⌉₊:ℝ)/r)
  unfold depth
  rw [← Real.rpow_natCast,← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2)]
  refine ⟨a.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) b),?_⟩
  have f := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
    (e.le.trans (add_le_add_right (div_le_div_of_nonneg_right u.le hr.le) 1))
  rw [Real.rpow_add_one (by norm_num : (2:ℝ) ≠ 0),div_eq_mul_one_div (logb 2 v+1) r,
    Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2),Real.rpow_add_one (by norm_num : (2:ℝ) ≠ 0),
    Real.rpow_logb (by norm_num) (by norm_num) p,mul_comm v,mul_comm _ (2:ℝ)] at f
  exact f

open FixedPoint.Draft (Shape)
variable {J : Type} [Fintype J] [Nonempty J] (P : Data J)

def scaleV := 4*P.p/P.z
def bits := depth (scaleV P) P.tau
def h := (1/2:ℝ)^bits P
def q := 1+1/(4*P.p)
def k := ⌈log (1/h P)/log (q P)⌉₊

theorem vpos : 1 < scaleV P := (one_lt_div P.z_pos).mpr (by linarith [P.hp,P.z_small,P.hε1])

omit [Nonempty J] in
theorem step : 0 < h P ∧ h P ≤ 1 ∧ 1 < q P := by
  have := P.pp
  exact ⟨by unfold h;positivity,pow_le_one₀ (by norm_num) (by norm_num),
    lt_add_of_pos_right _ (by positivity)⟩

def shape : Shape (P.p-1) P.z where
  k := k P
  n := Params.degree (P.z/4)
  bits := bits P
  h := h P
  hr := sub_pos.mpr P.hp
  hz := P.z_pos
  step := by
    have a := (dyadic (vpos P) P.tau_pos).1
    rw [scaleV,div_le_iff₀ P.z_pos] at a
    rw [sub_add_cancel,h,div_pow,one_pow,one_div,Real.inv_rpow (by positivity),
      ← div_eq_mul_inv,div_le_div_iff₀ (by positivity) (by norm_num : (0:ℝ)<4)]
    change P.p*4 ≤ P.z*((2:ℝ)^bits P)^P.tau
    unfold bits scaleV;linarith
  tail := Params.degree_ok (div_pos P.z_pos (by norm_num))
  cap := by
    obtain ⟨a,_,b⟩ := step P
    have e := (div_le_iff₀ (log_pos b)).mp (Nat.le_ceil (log (1/h P)/log (q P)))
    rw [← Real.log_pow] at e
    have l := (log_le_log_iff (by positivity : 0 < 1/h P)
      (pow_pos (zero_lt_one.trans b) _)).mp e
    rw [sub_add_cancel,mul_comm]
    exact (div_le_iff₀ a).mp l
  grid := by rw [h,div_pow,one_pow,div_mul_cancel₀ _ (by positivity)]

end FixedPoint.RatGame.Design
