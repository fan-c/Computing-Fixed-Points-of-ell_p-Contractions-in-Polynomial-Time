import FixedPoint.PaperCover

noncomputable section
open Finset Real
namespace FixedPoint.One.Paper

variable {J : Type} [Fintype J] [Nonempty J] {P : Input J}
  {Y : Feed P} {w : J → Axis} (b : Group (transformed Y w) (plan P))

def rounds (P : Input J) := 3 * Fintype.card J * ⌈logb 2 (1/ρ P)⌉₊ + 1

def weight (w : J → Axis) (C : J → Interval) := ∏ j, (w j).mass (C j)

theorem Group.growth (C : J → Interval) (hit : ∃ i, (C i).inside (b.box i)) :
    rexp (1/3) * weight w C ≤ weight b.nextAxis C := by
  classical
  obtain ⟨i,hi⟩ := hit
  have hn := prod_pos (s := univ) fun j _ => (w j).norm_pos (b.box j)
  have e : (∏ j, (1+(w j).mass (b.box j))) ≤ rexp (1/4) := by
    refine (prod_le_prod (fun j _ => ((w j).norm_pos _).le)
      (g := fun j => rexp ((w j).mass (b.box j))) (fun j _ => ?_)).trans ?_
    · rw [add_comm];exact Real.add_one_le_exp _
    · rw [← Real.exp_sum,Real.exp_le_exp];exact b.cheap
  have h : rexp (1/3) * (∏ j, (1+(w j).mass (b.box j))) ≤ 2 := by
    refine (mul_le_mul_of_nonneg_left e (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add,← Real.le_log_iff_exp_le (by norm_num : (0:ℝ)<2)]
    linarith [Real.log_two_gt_d9]
  let m := fun j => if j = i then (2:ℝ) else 1
  have pm : ∏ j,m j = 2 := by simp [m]
  refine le_trans (b := ∏ j, (m j*(w j).mass (C j)/(1+(w j).mass (b.box j)))) ?_ ?_
  · unfold weight
    rw [prod_div_distrib,prod_mul_distrib,pm,le_div_iff₀ hn,mul_right_comm]
    exact mul_le_mul_of_nonneg_right h (prod_nonneg fun j _ => (w j).nonneg _)
  apply prod_le_prod
  · intro j _
    exact div_nonneg (mul_nonneg (by unfold m;split <;> norm_num) ((w j).nonneg _))
      ((w j).norm_pos _).le
  intro j _
  by_cases g : j = i
  · subst j;simp [m,nextAxis,(w i).doubled _ _ hi]
  · simpa [m,g,nextAxis] using (w j).gain (b.box j) (C j)

structure Live (P : Input J) (w : J → Axis) (t : ℕ) : Prop where
  size : ∀ j, (w j).marks.card ≤ 2*t
  mass : ∀ v (hv : InCube v), (discounted P).G v = v →
    rexp (t/3) * ρ P ^ Fintype.card J ≤ weight w (target P v hv)

theorem uniformLive (P : Input J) : Live P (fun _ => Axis.start) 0 where
  size _ := by simp [Axis.start]
  mass v hv _ := by
    have k := prod_le_prod (s := univ) (fun _ _ => (radius P).1.le)
      (fun j _ => initial P v hv j)
    simpa [weight] using k

theorem Group.advance {t : ℕ} (l : Live P w t) (fail : b.missed) :
    Live P b.nextAxis (t+1) where
  size j := ((w j).tally _).trans (by linarith [l.size j])
  mass v hv hf := by
    have h := mul_le_mul_of_nonneg_left (l.mass v hv hf) (Real.exp_pos (1/3)).le
    rw [← mul_assoc,← Real.exp_add] at h
    rw [Nat.cast_succ,show ((t:ℝ)+1)/3 = 1/3+t/3 by ring]
    exact h.trans (b.growth _ (b.progress fail v hv hf))

theorem Live.time {t : ℕ} (l : Live P w t) : t < rounds P := by
  obtain ⟨v,hv,hf⟩ := (discounted P).fixed
  have he := (l.mass v hv hf).trans (show weight w (target P v hv) ≤ 1 from
    prod_le_one (fun j _ => (w j).nonneg _) fun j _ => (w j).upper _)
  have r := (radius P).1
  have a := Real.log_le_log (by positivity) he
  rw [Real.log_mul (by positivity) (by positivity),Real.log_exp,Real.log_pow,Real.log_one] at a
  have c : log (1/ρ P) ≤ (⌈logb 2 (1/ρ P)⌉₊ : ℝ) := by
    refine le_trans ?_ (Nat.le_ceil _)
    have n := Real.log_nonneg ((one_le_div r).mpr (radius P).2.1)
    unfold Real.logb
    rw [le_div_iff₀ (by linarith [Real.log_two_gt_d9] : 0 < log 2)]
    nlinarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  rw [one_div,Real.log_inv] at c
  apply Nat.lt_succ_of_le
  have u := mul_le_mul_of_nonneg_left c (Nat.cast_nonneg (α := ℝ) (Fintype.card J))
  exact_mod_cast (show (t:ℝ) ≤ 3 * Fintype.card J * (⌈logb 2 (1/ρ P)⌉₊ : ℝ) by rw [one_div]; linarith)

end FixedPoint.One.Paper
