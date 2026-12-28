import FixedPoint.Standard
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! A central cut in unit ball coordinates. The matrix maps the unit ball
forward. Its absolute determinant is the relative volume. -/
noncomputable section
open Finset Matrix Real
namespace FixedPoint.Ellipsoid

theorem transverse {n : ℝ} (h : 1 ≤ n) :
    ∃ a : ℝ, 0 < a ∧ (1 < n → a^2 = 1-(1/n)^2) ∧
      -(n-1)*log a - log (1+1/n) ≤ -1/(2*n+2) := by
  have hn : 0 < n := by linarith
  have hb : 0 < 1+1/n := by positivity
  have h₁ := Real.log_le_sub_one_of_pos (inv_pos.mpr hb)
  rw [Real.log_inv,show (1+1/n)⁻¹ = n/(n+1) by field_simp] at h₁
  have h₂ : 1/(n+1) ≤ log (1+1/n) := by
    linarith [show n/(n+1) + 1/(n+1) = 1 by field_simp]
  have he : -1/(2*n+2) = -(1/(n+1))/2 := by rw [show 2*n+2 = 2*(n+1) by ring];field_simp
  rw [he]
  rcases h.eq_or_lt with rfl|h
  · exact ⟨1,one_pos,by simp,by linarith⟩
  have ht : 1/n < 1 := (div_lt_one hn).mpr h
  have ha : 0 < 1-(1/n)^2 := by
    nlinarith [show 0 < 1/n by positivity]
  let a := Real.sqrt (1-(1/n)^2)
  have hsq : a^2 = 1-(1/n)^2 := Real.sq_sqrt ha.le
  refine ⟨a,Real.sqrt_pos.mpr ha,fun _ => hsq,?_⟩
  have h₃ := Real.log_le_sub_one_of_pos (inv_pos.mpr (show 0 < a^2 by rw [hsq];exact ha))
  rw [Real.log_inv,Real.log_pow,Nat.cast_ofNat,hsq] at h₃
  have h₄ : (n-1)*((1-(1/n)^2)⁻¹-1) = 1/(n+1) := by
    have hn' : 0 < n^2-1 := by nlinarith
    field_simp
    ring
  linarith [mul_le_mul_of_nonneg_left h₃ (sub_nonneg.mpr h.le)]

variable {I : Type} [Fintype I] [DecidableEq I]

def stretch (u : I → ℝ) (a t : ℝ) : Matrix I I ℝ :=
  a⁻¹ • (1 + replicateCol Unit ((a/(1+t)-1) • u) * replicateRow Unit u)

theorem determinant {u : I → ℝ} (hu : u ⬝ᵥ u = 1) {a t : ℝ} (ha : 0 < a) (ht : 0 < t)
    (bound : -((Fintype.card I:ℝ)-1)*log a - log (1+t) ≤ -1/(2*Fintype.card I+2)) :
    |(stretch u a t).det| ≤ Real.exp (-1/(2*Fintype.card I+2)) := by
  rw [stretch,det_smul,det_one_add_replicateCol_mul_replicateRow,
    dotProduct_smul,smul_eq_mul,hu,mul_one,add_sub_cancel,
    abs_of_pos (by positivity),← Real.log_le_log_iff (by positivity) (by positivity),
    Real.log_exp,Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_inv,
    Real.log_div ha.ne' (by positivity)]
  linarith

omit [DecidableEq I] in
theorem unit_norm {u z : I → ℝ} (hu : u ⬝ᵥ u = 1) (hz : z ⬝ᵥ z ≤ 1)
    : u ⬝ᵥ z ≤ 1 := by
  have h' : 0 ≤ (u-z) ⬝ᵥ (u-z) := sum_nonneg fun i _ => mul_self_nonneg _
  rw [sub_dotProduct,dotProduct_sub,dotProduct_sub,hu,dotProduct_comm z u] at h'
  linarith

omit [DecidableEq I] in
theorem retain_unit {u z : I → ℝ} (hu : u ⬝ᵥ u = 1) (hz : z ⬝ᵥ z ≤ 1)
    (h : 0 ≤ u ⬝ᵥ z) {a t : ℝ} (ht : 0 < t)
    (hs : Fintype.card I = 1 ∧ t = 1 ∨ a^2 = 1-t^2) :
    let v := a • z + (((1+t-a)*(u ⬝ᵥ z)-t) • u)
    v ⬝ᵥ v ≤ 1 := by
  have le := unit_norm hu hz
  have hh : a^2*((z ⬝ᵥ z)-(u ⬝ᵥ z)^2) ≤ (1-t^2)*(1-(u ⬝ᵥ z)^2) := by
    rcases hs with ⟨hi,rfl⟩ | hi
    · obtain ⟨j,hj⟩ := Fintype.card_eq_one_iff.mp hi
      have eq : (univ : Finset I) = {j} := by ext k;simp [hj k]
      simp only [dotProduct,eq,sum_singleton] at hu ⊢
      rw [mul_pow,pow_two (u j),hu];ring_nf;exact le_rfl
    · rw [← hi]
      gcongr
  dsimp only
  simp only [add_dotProduct,dotProduct_add,smul_dotProduct,dotProduct_smul,
    smul_eq_mul,hu,dotProduct_comm z u]
  linarith [mul_nonneg (mul_nonneg (show 0 ≤ 2*t*(1+t) by positivity) h)
    (sub_nonneg.mpr le)]

theorem reconstruct {u : I → ℝ} (hu : u ⬝ᵥ u = 1) (z : I → ℝ) {a t : ℝ}
    (ha : 0 < a) (ht : 0 < t) :
    let v := a • z + (((1+t-a)*(u ⬝ᵥ z)-t) • u)
    (t/(1+t)) • u + (stretch u a t) *ᵥ v = z := by
  intro v
  have hm : (replicateCol Unit ((a/(1+t)-1) • u) * replicateRow Unit u) *ᵥ v =
      ((a/(1+t)-1)*(u ⬝ᵥ v)) • u := by
    funext i
    rw [← mulVec_mulVec]
    simp [mulVec,dotProduct,mul_sum,sum_mul]
    apply sum_congr rfl;intros;ring
  have hv : u ⬝ᵥ v = (1+t)*(u ⬝ᵥ z)-t := by
    simp only [v,dotProduct_add,dotProduct_smul,smul_eq_mul,hu];ring
  rw [stretch,smul_mulVec,add_mulVec,one_mulVec,hm,hv]
  funext i
  simp only [v,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  field_simp
  ring

end FixedPoint.Ellipsoid
