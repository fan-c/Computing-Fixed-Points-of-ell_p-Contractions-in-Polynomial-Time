import FixedPoint.Geometry

/-! The affine image central cut as a total function. The only singularity
test is a zero vector test. No determinant is computed by the algorithm. -/
noncomputable section
open Finset Matrix Real
namespace FixedPoint.Ellipsoid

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

end FixedPoint.Ellipsoid
