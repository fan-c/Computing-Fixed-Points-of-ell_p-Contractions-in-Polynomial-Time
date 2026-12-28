import FixedPoint.RationalModel

noncomputable section
open Finset Real
namespace FixedPoint.RatGame.Data

variable {J : Type} [Fintype J] [Nonempty J] (P : Data J)

theorem base : P.μ ≤ 1/2*(P.ε/2)^P.p := by
  have h := P.hε
  exact P.mu_le.trans (mul_le_mul (by linarith [P.gamma_bound])
    (Real.rpow_le_rpow (by positivity) (by linarith) P.pp.le)
    (by positivity) (by norm_num))

theorem tiny : P.t ≤ P.ε/2 := by
  have g := P.hε
  have r := sub_pos.mpr P.hp
  have b : (P.ε/2)^P.p ≤ (P.ε/2)^(P.p-1) :=
    Real.rpow_le_rpow_of_exponent_ge (by positivity) (by linarith [P.hε1]) (by linarith)
  have a := mul_le_mul_of_nonneg_right (Problem.d_one (J := J)) P.z_pos.le
  apply (Real.rpow_le_rpow_iff P.tp.le (by positivity) r).mp
  linarith [P.base,P.threshold,P.dz,P.z_pos]

omit [Nonempty J] in
theorem power_id {u : ℝ} (hu : 0 ≤ u) : u^P.p = u*u^(P.p-1) := by
  have e := Real.rpow_add_of_nonneg hu (by norm_num : (0:ℝ) ≤ 1) (sub_nonneg.mpr P.hp.le)
  rwa [add_sub_cancel,Real.rpow_one] at e

theorem comparison {u : ℝ} (hu : u ∈ Set.Icc (0:ℝ) 1) :
    u^P.p ≤ P.score u + P.z/2 ∧ P.score u ≤ 9/8*u^P.p ∧ (P.t ≤ u → u^P.p ≤ P.score u) := by
  obtain ⟨l,r,t⟩ := P.bounds hu
  rw [P.power_id hu.1,score]
  have a := fun h => mul_le_mul_of_nonneg_left (t h) hu.1
  refine ⟨?_,by linarith [mul_le_mul_of_nonneg_left r hu.1],a⟩
  rcases le_total P.t u with e|e
  · linarith [a e,P.z_pos]
  · have h := (Real.rpow_le_rpow hu.1 e (sub_nonneg.mpr P.hp.le)).trans P.threshold
    linarith [mul_le_of_le_one_left (Real.rpow_nonneg hu.1 (P.p-1)) hu.2,mul_nonneg hu.1 l]

theorem diagnose {x} (hx : InCube x) :
    (P.test x → dp P.p (P.H x) x ≤ P.ε/2) ∧
    (¬ P.test x → P.ε/3 < dp P.p (P.H x) x) := by
  have b := P.comparison (u := P.ε/2) ⟨by linarith [P.hε],by linarith [P.hε1]⟩
  have a (j) := P.comparison (u := |P.residual x j|) ⟨abs_nonneg _,P.unit hx j⟩
  have e : dp P.p (P.H x) x ^P.p = ∑ j, |P.residual x j| ^ P.p := dp_pow P.pp _ _
  have hp := P.hε
  unfold test
  by_cases int : P.p-1 = (⌊P.p-1⌋₊:ℝ)
  · have ex (u : ℝ) (h : 0 ≤ u) : P.score u = u^P.p := by
      rw [P.power_id h,score,power,pw]
      rw [if_pos int]
      exact congrArg (u * ·) (by conv => rhs; rw [int,Real.rpow_natCast])
    have a : (∑ j, P.score |P.residual x j|) = dp P.p (P.H x) x ^ P.p := by
      rw [e]
      exact sum_congr rfl fun _ _ => ex _ (abs_nonneg _)
    rw [if_pos int,one_mul,ex _ (by positivity),a,
      Real.rpow_le_rpow_iff (dp_nonneg _ _ _) (by positivity) P.pp]
    exact ⟨fun h => h,fun h => by linarith [lt_of_not_ge h]⟩
  rw [if_neg int]
  constructor
  · intro h
    have l := sum_le_sum (s := univ) fun j _ => (a j).1
    rw [← e,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul] at l
    apply (Real.rpow_le_rpow_iff (dp_nonneg _ _ _) (by positivity) P.pp).mp
    linarith [P.dz,b.2.1,P.base,P.mu_pos]
  · intro h
    have l := sum_le_sum (s := univ) fun j _ => (a j).2.1
    rw [← mul_sum,← e] at l
    have q : (P.ε/3)^P.p ≤ 2/3*(P.ε/2)^P.p := by
      rw [show P.ε/3 = 2/3*(P.ε/2) by ring,Real.mul_rpow (by norm_num) (by positivity)]
      exact mul_le_mul_of_nonneg_right ((Real.rpow_le_rpow_of_exponent_ge
        (by norm_num : (0:ℝ)<2/3) (by norm_num) P.hp.le).trans_eq (Real.rpow_one _))
        (by positivity)
    apply (Real.rpow_lt_rpow_iff (by positivity) (dp_nonneg _ _ _) P.pp).mp
    linarith [b.2.2 P.tiny]

theorem success {x} (hx : InCube x) (h : P.test x) : dp P.p (P.F₀ x) x ≤ P.ε := by
  have hd := Problem.d_one (J := J)
  have hs : (Fintype.card J:ℝ)*P.γ ≤ P.ε/8 := by unfold Problem.γ;field_simp;exact le_rfl
  have a := discount_accept P.hp P.gamma_pos.le hs (P.cube _ hx) ((P.diagnose hx).1 h)
  have e := P.err x hx
  change dp P.p (P.O x) (P.F₀ x) ≤ P.z at e
  rw [dp_comm] at e
  linarith [P.z_small,dp_tri P.hp.le (P.F₀ x) (P.O x) x,P.hε]

end FixedPoint.RatGame.Data
