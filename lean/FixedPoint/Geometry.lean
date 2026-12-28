import FixedPoint.Ellipsoid
import FixedPoint.BoxDuality

/-! Instantiate the geometric API, including relative volume, from matrix
algebra and Mathlib's determinant formula for Lebesgue measure. -/
noncomputable section
open Finset Matrix MeasureTheory Real
namespace FixedPoint.Ellipsoid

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

omit [DecidableEq I] in
theorem normalize (v : I → ℝ) (hv : v ≠ 0) :
    ∃ u : I → ℝ, u ⬝ᵥ u = 1 ∧ ∀ z, 0 ≤ v ⬝ᵥ z → 0 ≤ u ⬝ᵥ z := by
  have hp : 0 < v ⬝ᵥ v := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hv
    exact sum_pos' (fun j _ => mul_self_nonneg (v j)) ⟨i,mem_univ _,mul_self_pos.mpr hi⟩
  let r := Real.sqrt (v ⬝ᵥ v)
  have hr : 0 < r := Real.sqrt_pos.mpr hp
  refine ⟨r⁻¹ • v,?_,fun z hz => ?_⟩
  · rw [smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,
      ← show r^2 = v ⬝ᵥ v from Real.sq_sqrt hp.le]
    field_simp
  · rw [smul_dotProduct,smul_eq_mul]
    exact mul_nonneg (inv_pos.mpr hr).le hz

theorem cut [Nonempty I] (e : Shape I) (g : I → ℝ) (hg : ∃ i, g i ≠ 0) :
    ∃ f : Shape I, |f.A.det| ≤ |e.A.det| * Real.exp (-1/(2*(Fintype.card I:ℝ)+2)) ∧
      ∀ y ∈ body e, g ⬝ᵥ e.c ≤ g ⬝ᵥ y → y ∈ body f := by
  by_cases h : e.A.det = 0
  · exact ⟨e,by simp [h],fun _ hy _ => hy⟩
  have nv : g ᵥ* e.A ≠ 0 := by
    intro eq
    have hi := vecMul_injective_iff_isUnit.mpr
      ((isUnit_iff_isUnit_det e.A).mpr (isUnit_iff_ne_zero.mpr h))
    have ge : g = 0 := hi (eq.trans (zero_vecMul _).symm)
    obtain ⟨i,hg⟩ := hg
    exact hg (congrFun ge i)
  obtain ⟨u,hu,hs⟩ := normalize _ nv
  have hn : 1 ≤ (Fintype.card I:ℝ) := by exact_mod_cast Fintype.card_pos
  obtain ⟨a,ha,hsq,hb⟩ := transverse hn
  let t := 1/(Fintype.card I:ℝ)
  have ht : 0 < t := by exact div_pos one_pos (by linarith)
  refine ⟨⟨e.c + e.A *ᵥ ((t/(1+t)) • u), e.A * stretch u a t⟩, ?_,?_⟩
  · dsimp only
    rw [det_mul,abs_mul]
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

def central [Nonempty I] {ν R : ℝ} (hν : 0 < ν) (hR : 0 < R) : EAH.Central I (Shape I) ν R where
  start := ⟨0,R • 1⟩
  center := Shape.c
  body := body
  vol e := |e.A.det|
  initial y hy := by
    refine ⟨R⁻¹ • y,?_,?_⟩
    · rw [smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,← mul_assoc,← pow_two,
        inv_pow, inv_mul_le_iff₀ (by positivity),mul_one]
      simpa [dotProduct,pow_two] using hy
    · simp [smul_mulVec,hR.ne']
  vol_init := by simp [abs_of_pos (pow_pos hR _)]
  lower e x := lower e x hν
  cut := cut

end FixedPoint.Ellipsoid

namespace FixedPoint.EAH

theorem geometry {ζ : ℝ} (hz : 0 < ζ) : Geometry ζ := by
  intro I _ _
  classical
  have hn : 0 < (Fintype.card I:ℝ) := by exact_mod_cast Fintype.card_pos
  exact ⟨Ellipsoid.Shape I,⟨Ellipsoid.central (by unfold tolerance; positivity)
    (by unfold radius; positivity)⟩⟩

theorem primitives {ζ : ℝ} (hz : 0 < ζ) (hu : ζ ≤ 1) : Backend ζ :=
  backend hz hu (geometry hz) exact_lp

end FixedPoint.EAH
