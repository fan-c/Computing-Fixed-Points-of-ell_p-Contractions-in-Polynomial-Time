import FixedPoint.Walk

/-! Truncate the final balanced law. All widths are measured after clipping.
The signed test only needs a one-sided inequality at the cube boundary. -/
noncomputable section
open Finset Real
namespace FixedPoint.One

variable {J A : Type} [Fintype J] [Fintype A]

theorem condition (μ : Law A) {α : ℝ} (hα : 0 < α) (hs : (Fintype.card A:ℝ)*α < 1) :
    ∃ (ν : Law A) (p : ℝ), 0 < p ∧ 1-Fintype.card A*α ≤ p ∧
      (∀ i, 0 < ν.w i → α ≤ μ.w i) ∧
      ∀ f : A → ℝ, p * ν.avg f = ∑ i, (if α ≤ μ.w i then μ.w i else 0) * f i := by
  let w := fun i => if α ≤ μ.w i then μ.w i else 0
  have hn (i) : 0 ≤ w i := by unfold w;split <;> simp [μ.pos]
  let p := ∑ i, w i
  have hp : 1-Fintype.card A*α ≤ p := by
    have e : ∀ i, μ.w i - α ≤ w i := by
      intro i;unfold w;split <;> linarith
    simpa [sum_sub_distrib,μ.total,p] using sum_le_sum (s := univ) fun i _ => e i
  have h : 0 < p := by linarith
  refine ⟨⟨fun i => w i/p,fun i => div_nonneg (hn i) h.le,by rw [← sum_div];exact div_self h.ne'⟩,
    p,h,hp,fun i hi => ?_,fun f => ?_⟩
  · by_contra h'
    simp [w,h'] at hi
  · simp only [Law.avg,mul_sum]
    exact sum_congr rfl fun i _ => by rw [← mul_assoc,mul_div_cancel₀ _ h.ne']

theorem truncation {μ ν : Law A} {α p : ℝ} (hα : 0 < α)
    (eq : ∀ f : A → ℝ, p*ν.avg f = ∑ i,(if α ≤ μ.w i then μ.w i else 0)*f i)
    {f : A → ℝ} {R : ℝ} (hr : 0 ≤ R) (h : ∀ i, -R ≤ f i) (zero : μ.avg f = 0) :
    p*ν.avg f ≤ (Fintype.card A:ℝ)*α*R := by
  rw [eq]
  have he (i) : (if α ≤ μ.w i then μ.w i else 0)*f i ≤ μ.w i*f i + α*R := by
    split
    · exact le_add_of_nonneg_right (mul_nonneg hα.le hr)
    · next hi => linarith [mul_le_mul_of_nonneg_left (h i) (μ.pos i),
        mul_le_mul_of_nonneg_right (le_of_not_ge hi) hr]
  refine (sum_le_sum (s := univ) fun i _ => he i).trans_eq ?_
  rw [sum_add_distrib,show ∑ i, μ.w i * f i = 0 from zero,sum_const,card_univ,nsmul_eq_mul]
  ring

omit [Fintype J] in
theorem log_atom (μ : Law A) (z : A → J → ℝ) (s : Sign J) (r : ℝ) (i : A)
    {α : ℝ} (hp : 0 < α) (hi : α ≤ μ.w i) :
    log α + r*sgn s.2*z i s.1 ≤ log (μ.avg (M r z s)) := by
  have ht : α * M r z s i ≤ μ.avg (M r z s) :=
    (mul_le_mul_of_nonneg_right hi (Real.exp_pos _).le).trans
      (single_le_sum (s := univ) (f := fun j => μ.w j * M r z s j)
        (fun j _ => mul_nonneg (μ.pos j) (Real.exp_pos _).le) (mem_univ i))
  have hh := Real.log_le_log (mul_pos hp (Real.exp_pos _)) ht
  rw [Real.log_mul hp.ne' (Real.exp_pos _).ne',Real.log_exp] at hh
  exact hh

theorem widths (μ : Law A) (z : A → J → ℝ) {r α : ℝ} (hr : 0 < r) (ha : 0 < α)
    (u v : J → A) (hu : ∀ j, α ≤ μ.w (u j)) (hv : ∀ j, α ≤ μ.w (v j)) :
    r * (∑ j, (clip (z (u j)) j - clip (z (v j)) j)) ≤
      potential r μ z + 2*Fintype.card J*log (1/α) := by
  have le (j : J) : r*(clip (z (u j)) j - clip (z (v j)) j) ≤
      (∑ b,log (μ.avg (M r z (j,b)))) + 2*log (1/α) := by
    have pair (i k : A) (hi : α ≤ μ.w i) (hk : α ≤ μ.w k) :
        r*(z i j-z k j) ≤ (∑ b,log (μ.avg (M r z (j,b)))) + 2*log (1/α) := by
      have h₁ := log_atom μ z (j,true) r i ha hi
      have h₂ := log_atom μ z (j,false) r k ha hk
      simp only [sgn,if_true,Bool.false_eq_true,if_false] at h₁ h₂
      rw [Fintype.sum_bool,one_div,Real.log_inv];linarith
    have he := (le_abs_self _).trans (unit_lip (z (u j) j) (z (v j) j))
    apply (mul_le_mul_of_nonneg_left he hr.le).trans
    rcases le_total (z (v j) j) (z (u j) j) with h|h
    · rw [abs_of_nonneg (sub_nonneg.mpr h)]; exact pair _ _ (hu j) (hv j)
    · rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr h)]; exact pair _ _ (hv j) (hu j)
  have ht := sum_le_sum (s := univ) fun j _ => le j
  rw [← mul_sum,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul] at ht
  rw [potential,Fintype.sum_prod_type]
  linarith

def compatible (u s : J → ℝ) := ∀ j, (u j = 0 → 0 ≤ s j) ∧ (u j = 1 → s j ≤ 0)

structure Concentrated (G : Map J) (δ : ℝ) (c : Cloud J) : Prop where
  small : Fintype.card c.A ≤ Fintype.card J + 1
  cube : ∀ i, InCube (c.z i)
  span : ∀ u v : J → c.A, ∑ j, (c.z (u j) j-c.z (v j) j) ≤ 1/8
  test : ∀ s : J → ℝ, (∀ j, |s j| ≤ 1) → (∀ i, compatible (c.z i) s) →
    c.μ.avg (fun i => ∑ j, (G.G (c.z i) j-c.z i j)*s j) ≤ δ

omit [Fintype J] in
theorem clip_sign {z s : J → ℝ} (h : compatible (clip z) s) (j : J) :
    (z j-clip z j)*s j ≤ 0 := by
  by_cases hl : z j ≤ 0
  · have eq : clip z j = 0 := max_eq_left ((min_le_right _ _).trans hl)
    rw [eq,sub_zero]
    exact mul_nonpos_of_nonpos_of_nonneg hl ((h j).1 eq)
  by_cases hu : 1 ≤ z j
  · have eq : clip z j = 1 := by simp [clip,unit,hu]
    rw [eq]
    exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hu) ((h j).2 eq)
  simp [clip,unit,min_eq_right (le_of_not_ge hu),max_eq_right (le_of_not_ge hl)]

variable {G : Map J} {h δ : ℝ} (o : Oracle G h δ)

theorem compare {s : J → ℝ} (hs : ∀ j, |s j| ≤ 1) (z : J → ℝ)
    (hc : compatible (clip z) s) :
    ∑ j,(G.G (clip z) j-clip z j)*s j ≤ (∑ j,residual o 1 z j*s j)+o.ν := by
  have he := dual_bound s hs (G.G (clip z)) (o.eval z)
  rw [symm,mul_one] at he
  apply le_trans _ (add_le_add le_rfl (he.trans (o.error z)))
  rw [← sum_add_distrib]
  exact sum_le_sum fun j _ => by unfold residual;linarith [clip_sign hc j]

theorem trunc_balance {μ ν : Law A} {α p D : ℝ} (hα : 0 < α)
    (eq : ∀ f : A → ℝ, p*ν.avg f = ∑ i,(if α ≤ μ.w i then μ.w i else 0)*f i)
    (hp : 1/2 ≤ p) (hd : 0 ≤ D) (hδ : 0 < δ)
    (ha : (Fintype.card A:ℝ)*α*(Fintype.card J+D) ≤ δ/8)
    (z : A → J → ℝ) (hz : ∀ i, dist₁ (z i) 0 ≤ D)
    (bal : balanced o 1 μ z) (s : J → ℝ) (hs : ∀ j, |s j| ≤ 1) :
    ν.avg (fun i => ∑ j,residual o 1 (z i) j*s j) ≤ δ/2 := by
  let f := fun i => ∑ j,residual o 1 (z i) j*s j
  have zero : μ.avg f = 0 := by
    unfold balanced at bal
    simp only [f,Law.sum,Law.right,bal,zero_mul,sum_const_zero]
  have hh (i) : -((Fintype.card J:ℝ)+D) ≤ f i := by
    have h₁ := dual_bound s hs (z i) (o.eval (z i))
    rw [mul_one] at h₁
    have h₂ : dist₁ 0 (o.eval (z i)) ≤ (Fintype.card J:ℝ) := by
      simpa [dist₁] using (sum_le_sum (s := univ) (g := fun _ : J => (1:ℝ))
        (fun j _ => (show |o.eval (z i) j| ≤ 1 by rw [abs_of_nonneg (o.cube (z i) j).1];exact (o.cube (z i) j).2)))
    have h₃ : f i = -(∑ j,(z i j-o.eval (z i) j)*s j) := by
      rw [← sum_neg_distrib]
      exact sum_congr rfl fun j _ => by unfold residual;ring
    linarith [hz i,triangle (z i) 0 (o.eval (z i))]
  have hw := (truncation hα eq (by positivity) hh zero).trans ha
  exact le_of_mul_le_mul_left (hw.trans (by nlinarith)) (show 0 < p by linarith)

end FixedPoint.One
