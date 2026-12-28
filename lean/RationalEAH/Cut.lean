import RationalEAH.Shape
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! A central cut in unit ball coordinates. The matrix maps the unit ball
forward. Its absolute determinant is the relative volume. -/
noncomputable section
open Finset Matrix Real
namespace PolyOracle.Ellipsoid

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

end PolyOracle.Ellipsoid

open Finset Matrix MeasureTheory Real
namespace PolyOracle.Ellipsoid

variable {I : Type} [Fintype I] [DecidableEq I]

structure Shape (I : Type) where
  c : I → ℝ
  A : Matrix I I ℝ

def body (e : Shape I) := {y | ∃ z : I → ℝ, z ⬝ᵥ z ≤ 1 ∧ e.c + e.A *ᵥ z = y}

omit [DecidableEq I] in
theorem coord {z : I → ℝ} (h : z ⬝ᵥ z ≤ 1) (i : I) : |z i| ≤ 1 := by
  have t := (single_le_sum (s := univ) (f := fun j => z j*z j)
    (fun j _ => mul_self_nonneg _) (mem_univ i)).trans h
  rw [abs_le]; constructor <;> nlinarith

omit [DecidableEq I] in
theorem cube_measure (x : I → ℝ) {r : ℝ} (hr : 0 ≤ r) :
    volume (Set.Icc (fun j => x j-r) (fun j => x j+r)) =
      ENNReal.ofReal ((2*r)^Fintype.card I) := by
  rw [Real.volume_Icc_pi]
  simp only [show ∀ i, x i+r-(x i-r) = 2*r from fun i => by ring,prod_const,card_univ,
    ENNReal.ofReal_pow (by positivity : 0 ≤ 2*r)]

theorem lower (e : Shape I) (x : I → ℝ) {ν : ℝ} (hν : 0 < ν)
    (inside : ∀ y, EAH.near ν x y → y ∈ body e) :
    ν^Fintype.card I ≤ |e.A.det| := by
  let d := x-e.c
  have subset : Set.Icc (fun j => d j-ν) (fun j => d j+ν) ⊆
      (toLin' e.A) '' Set.Icc (fun _ => (0:ℝ)-1) (fun _ => (0:ℝ)+1) := by
    intro v hv
    obtain ⟨z,hz,eq⟩ := inside (e.c+v) (fun j => by
      have hl := hv.1 j
      have hu := hv.2 j
      simp only [d,Pi.sub_apply,Pi.add_apply] at hl hu ⊢
      rw [abs_le];constructor <;> linarith)
    refine ⟨z,⟨fun i => ?_,fun i => ?_⟩,add_left_cancel eq⟩
    · simpa using (abs_le.mp (coord hz i)).1
    · simpa using (abs_le.mp (coord hz i)).2
  have h := measure_mono (μ := volume) subset
  rw [cube_measure d hν.le,Measure.addHaar_image_linearMap,LinearMap.det_toLin',
    cube_measure (fun _ => 0) zero_le_one,← ENNReal.ofReal_mul (abs_nonneg _),
    ENNReal.ofReal_le_ofReal_iff (by positivity),mul_one,mul_pow,mul_comm |e.A.det|] at h
  exact le_of_mul_le_mul_left h (by positivity)

end PolyOracle.Ellipsoid

/-! The affine image central cut as a total function. The only singularity
test is a zero vector test. No determinant is computed by the algorithm. -/
noncomputable section
open Finset Matrix Real
namespace PolyOracle.Ellipsoid

def axis (n : ℝ) := if n = 1 then 1 else Real.sqrt (1-(1/n)^2)

theorem axis_spec {n : ℝ} (h : 1 ≤ n) :
    0 < axis n ∧ (1 < n → (axis n)^2 = 1-(1/n)^2) ∧
      -(n-1)*log (axis n) - log (1+1/n) ≤ -1/(2*n+2) := by
  obtain ⟨a,ha,hb,hc⟩ := transverse h
  rcases h.eq_or_lt with rfl|h
  · simp [axis] at hc ⊢
    exact hc
  · have e : axis n = a := by rw [axis,if_neg h.ne',← hb h,Real.sqrt_sq ha.le]
    rw [e]
    exact ⟨ha,hb,hc⟩

variable {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]

def direction (v : I → ℝ) := (Real.sqrt (v ⬝ᵥ v))⁻¹ • v

omit [DecidableEq I] [Nonempty I] in
theorem direction_spec (v : I → ℝ) (hv : v ≠ 0) :
    direction v ⬝ᵥ direction v = 1 ∧ ∀ z, 0 ≤ v ⬝ᵥ z → 0 ≤ direction v ⬝ᵥ z := by
  have hp : 0 < v ⬝ᵥ v := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hv
    exact sum_pos' (fun j _ => mul_self_nonneg (v j)) ⟨i,mem_univ _,mul_self_pos.mpr hi⟩
  let r := Real.sqrt (v ⬝ᵥ v)
  have hr : 0 < r := Real.sqrt_pos.mpr hp
  unfold direction
  refine ⟨?_,fun z hz => ?_⟩
  · rw [smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,
      ← show r^2 = v ⬝ᵥ v from Real.sq_sqrt hp.le]
    field_simp
    rw [Real.sqrt_sq hr.le]
  · rw [smul_dotProduct,smul_eq_mul]
    exact mul_nonneg (inv_pos.mpr hr).le hz

def advance (e : Shape I) (g : I → ℝ) : Shape I :=
  let v := g ᵥ* e.A
  if v = 0 then e else
    let u := direction v
    let t := 1/(Fintype.card I:ℝ)
    ⟨e.c + e.A *ᵥ ((t/(1+t)) • u), e.A * stretch u (axis (Fintype.card I)) t⟩

theorem advance_spec (e : Shape I) (g : I → ℝ) (hg : ∃ i, g i ≠ 0) :
    |(advance e g).A.det| ≤ |e.A.det| * Real.exp (-1/(2*(Fintype.card I:ℝ)+2)) ∧
      ∀ y ∈ body e, g ⬝ᵥ e.c ≤ g ⬝ᵥ y → y ∈ body (advance e g) := by
  by_cases nv : g ᵥ* e.A = 0
  · have hd : e.A.det = 0 := by
      by_contra h
      have hi := vecMul_injective_iff_isUnit.mpr
        ((isUnit_iff_isUnit_det e.A).mpr (isUnit_iff_ne_zero.mpr h))
      have ge : g = 0 := hi (nv.trans (zero_vecMul _).symm)
      obtain ⟨i,hg⟩ := hg
      exact hg (congrFun ge i)
    simp only [advance,if_pos nv]
    exact ⟨by simp [hd],fun _ hy _ => hy⟩
  simp only [advance,if_neg nv]
  let u := direction (g ᵥ* e.A)
  let a := axis (Fintype.card I)
  obtain ⟨hu,hs⟩ := direction_spec _ nv
  have hn : 1 ≤ (Fintype.card I:ℝ) := by exact_mod_cast Fintype.card_pos
  obtain ⟨ha,hsq,hb⟩ := axis_spec hn
  let t := 1/(Fintype.card I:ℝ)
  have ht : 0 < t := by exact div_pos one_pos (by linarith)
  constructor
  · rw [det_mul,abs_mul]
    exact mul_le_mul_of_nonneg_left (determinant hu ha ht hb) (abs_nonneg _)
  · rintro _ ⟨z,hz,rfl⟩ hge
    rw [dotProduct_add,dotProduct_mulVec,le_add_iff_nonneg_right] at hge
    have hh : Fintype.card I = 1 ∧ t = 1 ∨ a^2 = 1-t^2 := by
      rcases hn.eq_or_lt with hn|hn
      · exact Or.inl ⟨by exact_mod_cast hn.symm,by simp [t,← hn]⟩
      · exact Or.inr (hsq hn)
    refine ⟨_,retain_unit hu hz (hs z hge) ht hh,?_⟩
    dsimp only
    rw [add_assoc,← mulVec_mulVec,← mulVec_add,reconstruct hu z ha ht]

end PolyOracle.Ellipsoid
