import FixedPoint.SignedShift

/-! The logarithmic moment potential and support reduction in the signed walk. -/
noncomputable section
open Finset Real
namespace FixedPoint.One
variable {J A : Type} [Fintype J] [Fintype A]

def M (r : ℝ) (z : A → J → ℝ) (s : Sign J) (i : A) :=
  rexp (r*sgn s.2*z i s.1)

def potential (r : ℝ) (μ : Law A) (z : A → J → ℝ) :=
  ∑ s : Sign J, log (μ.avg (M r z s))

theorem positive (μ : Law A) (f : A → ℝ) (hf : ∀ i, 0 < f i) : 0 < μ.avg f := by
  obtain ⟨a,_,ha⟩ := μ.exists_le f
  exact (hf a).trans_le ha

omit [Fintype J] in
theorem moment_pos (r : ℝ) (μ : Law A) (z : A → J → ℝ) (s : Sign J) :
    0 < μ.avg (M r z s) := positive μ _ (fun _ => Real.exp_pos _)

def tangentCost (r : ℝ) (μ : Law A) (z : A → J → ℝ) (i : A) :=
  ∑ s : Sign J, M r z s i * (μ.avg (M r z s))⁻¹

theorem tangent_le (r : ℝ) (μ ν : Law A) (z : A → J → ℝ)
    (h : ν.avg (tangentCost r μ z) ≤ μ.avg (tangentCost r μ z)) :
    potential r ν z ≤ potential r μ z := by
  have aux (s : Sign J) :
      log (ν.avg (M r z s)) - log (μ.avg (M r z s)) ≤
      ν.avg (M r z s) * (μ.avg (M r z s))⁻¹ - μ.avg (M r z s) * (μ.avg (M r z s))⁻¹ := by
    have hp := moment_pos r μ z s
    have hq := moment_pos r ν z s
    rw [mul_inv_cancel₀ hp.ne',← Real.log_div hq.ne' hp.ne',← div_eq_mul_inv]
    exact Real.log_le_sub_one_of_pos (div_pos hq hp)
  have hh := sum_le_sum (s := univ) fun s _ => aux s
  rw [sum_sub_distrib,sum_sub_distrib] at hh
  unfold tangentCost at h
  simp only [Law.sum,Law.right] at h
  unfold potential;linarith

theorem prune (r : ℝ) (μ : Law A) (z : A → J → ℝ) (v : A → J → ℝ) :
    ∃ ν : Law A, Fintype.card ν.Support ≤ Fintype.card J+1 ∧
      (∀ j, ν.avg (fun i => v i j) = μ.avg (fun i => v i j)) ∧
      potential r ν z ≤ potential r μ z := by
  obtain ⟨ν,hv,_,he,hp⟩ := μ.sparsify v (tangentCost r μ z)
  exact ⟨ν,hv.card,he,tangent_le r μ ν z hp⟩

theorem restrict_moment (r : ℝ) (μ : Law A) (z : A → J → ℝ) :
    potential r μ.onSupport (fun i => z i.val) = potential r μ z := by
  exact sum_congr rfl fun s _ => congrArg log (μ.sum_support (M r z s))

variable [DecidableEq J]
def factor (b : ℝ) (s a : Sign J) := rexp (log b * sgn s.2 * dir a s.1)

theorem sum_factor {β : ℝ} (h : 0 < β) (a : Sign J) :
    ∑ s, (factor (1+β) s a - 1) ≤ β^2 := by
  have hb : 0 < 1+β := by positivity
  rw [Fintype.sum_prod_type,sum_eq_single a.1]
  · have he : (1+β)⁻¹ ≤ 1-β+β^2 := by
      rw [inv_le_iff_one_le_mul₀ hb];nlinarith [pow_pos h 3]
    rcases a with ⟨i,b⟩
    cases b <;> simp [factor,sgn,dir,Real.exp_neg,Real.exp_log hb] <;> linarith
  · intro j _ h
    simp [factor,dir,Ne.symm h]
  · simp

theorem increment {β : ℝ} (hβ : 0 < β) (πs : Law (Sign J)) :
    ∑ s, log (πs.avg (factor (1+β) s)) ≤ β^2 := by
  have h (s : Sign J) : log (πs.avg (factor (1+β) s)) ≤ πs.avg (fun a => factor (1+β) s a - 1) := by
    rw [Law.sub,Law.const]
    exact Real.log_le_sub_one_of_pos (positive πs _ fun _ => Real.exp_pos _)
  exact (sum_le_sum (s := univ) fun s _ => h s).trans (by
    rw [← Law.sum];exact πs.le (sum_factor hβ))

theorem growth {β h : ℝ} (hβ : 0 < β) (hh : 0 < h) (μ : Law A)
    (z : A → J → ℝ) (πs : Law (Sign J)) :
    let r := log (1+β) / h
    potential r (joint πs (fun _ => μ)) (fun p => move h (z p.2) p.1) ≤ potential r μ z + β^2 := by
  intro r
  have he (s : Sign J) :
      (joint πs (fun _ => μ)).avg (M r (fun p => move h (z p.2) p.1) s) =
        μ.avg (M r z s) * πs.avg (factor (1+β) s) := by
    have hf (a : Sign J) (i : A) :
        M r (fun p : Sign J × A => move h (z p.2) p.1) s (a,i) = M r z s i * factor (1+β) s a := by
      rw [M,M,factor,← Real.exp_add]
      congr 1
      dsimp only [move,r];field_simp
    rw [joint_avg]
    simp only [hf,Law.right,Law.scale]
  have hl (s) : log (μ.avg (M r z s) * πs.avg (factor (1+β) s)) =
      log (μ.avg (M r z s)) + log (πs.avg (factor (1+β) s)) :=
    Real.log_mul (moment_pos _ _ _ _).ne' (positive πs _ fun _ => Real.exp_pos _).ne'
  simp only [potential,he,hl,sum_add_distrib]
  exact add_le_add le_rfl (increment hβ πs)

end FixedPoint.One
