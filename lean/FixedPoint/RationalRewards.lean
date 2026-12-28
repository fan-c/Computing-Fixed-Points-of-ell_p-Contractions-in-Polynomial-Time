import FixedPoint.RationalChoice

noncomputable section
open Finset Real
namespace FixedPoint.RatGame.View
variable {J : Type} [Fintype J] [Nonempty J] [DecidableEq J]
  {P : Data J} {s : Scale (P.p-1) P.z} {b : State J} {w : View b}

omit [DecidableEq J] in
theorem recover_cost {A B E : Type} [Fintype B] [Fintype E] (μ : Law B) (c : B → J → E → ℝ) (α T Q : J → E → ℝ)
    (err : J → E → A → ℝ) (y : J → A) {ζ m M : ℝ}
    (hz : 0 ≤ ζ) (hs : (Fintype.card J : ℝ) * ζ = M/8)
    (mass : ∀ b j, ∑ e, |c b j e| ≤ 1)
    (boundary : ∀ b, 3/4 * M ≤ pairing (c b) T)
    (game : μ.avg (fun b => pairing (c b) Q + m * D (c b) α) ≤ 2 * (ζ/2))
    (approx : ∀ j e, |T j e - Q j e| ≤ ζ + err j e (y j)) :
    M/2 + m * μ.avg (fun b => D (c b) α) ≤ ∑ j, Ej μ c err j (y j) := by
  have hx : μ.avg (fun b => pairing (c b) T) - μ.avg (fun b => pairing (c b) Q) ≤
      ∑ j, ∑ e, cbar μ c j e * (ζ + err j e (y j)) := by
    rw [← Law.sub]
    simp only [pairing, ← sum_sub_distrib, ← mul_sub, Law.sum, Law.right, cbar]
    apply sum_le_sum
    intro j _
    apply sum_le_sum
    intro e _
    rw [← Law.right, ← Law.right]
    apply Law.mono
    intro b
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (approx j e) (abs_nonneg _)
  have hc : ∑ j, ∑ e, cbar μ c j e * ζ ≤ Fintype.card J * ζ := by
    refine (sum_le_sum (g := fun _ => ζ) fun j _ => ?_).trans_eq (by simp)
    rw [← sum_mul]
    apply mul_le_of_le_one_left hz
    unfold cbar
    rw [← Law.sum]
    exact μ.le (fun b => mass b j)
  simp only [mul_add, sum_add_distrib] at hx
  rw [Law.add, Law.scale] at game
  unfold Ej
  linarith [μ.ge boundary,mul_le_mul_of_nonneg_right (Problem.d_one (J := J)) hz]


def Budget (s : Scale (P.p-1) P.z) :=
  (Fintype.card J:ℝ)*(((dim s:ℝ)+2)*(1/(s.N:ℝ))) ≤ 1/8

structure Aligned (s : Scale (P.p-1) P.z) (w : View b) (d : State J) : Prop where
  cuts : ∃ n, Cuts b n d
  mid : ∀ j, d.separates j (w.m j)
  fine : ∀ j e, d.separates j (w.v s j e)
  left : ∀ j e, d.separates j (w.C s j e).a
  right : ∀ j e, d.separates j (w.C s j e).b

namespace Ticket
variable (t : w.Ticket s)

def c (i : t.A) := (t.t i).c
def inc (i : t.A) (j : J) (x : ℝ) :=
  w.v s j (t.k i j).castSucc ≤ x ∧ x ≤ w.v s j (t.k i j).succ
def other (j : J) (x : ℝ) := j = t.label.1 ∧ side (w.m j) x ≠ t.label.2
def meanE := t.μ.avg (fun i => D (t.c i) (w.mean s))
def ν := P.μ/2 + 8*t.meanE
def residual (j : J) (x : ℝ) := Ej t.μ t.c (w.error s) j x
def reward (j : J) (x : ℝ) :=
  flag (∃ i, t.inc i j x) + flag (t.other j x) + t.residual j x/t.ν

omit [Nonempty J] in
theorem positive : 0 ≤ t.meanE := by
  apply Dbar_nonneg
  intro j e
  rw [mean,(w.valid j).correct,(w.valid j).correct]
  exact mul_nonneg (sub_nonneg.mpr (b.monotone j (w.C s j e).lt.le)) (le_max_right _ _)

theorem denom : 0 < t.ν := by
  unfold ν;linarith [t.positive,P.mu_pos]

theorem rest (j : J) (x : ℝ) : 0 ≤ t.residual j x/t.ν :=
  by
    apply div_nonneg _ t.denom.le
    unfold residual Ej error height
    apply sum_nonneg
    intro e _
    exact mul_nonneg (cbar_nonneg t.μ t.c j e)
      (mul_nonneg (le_max_right _ _) (flag_nonneg _))

theorem nonneg (j : J) (x : ℝ) : 0 ≤ t.reward j x :=
  add_nonneg (add_nonneg (flag_nonneg _) (flag_nonneg _)) (t.rest j x)

theorem cover {a y : J → ℝ} (ha : InCube a) (fix : P.F a = a) (hy : InCube y)
    (near : P.close a y) : 1 ≤ ∑ j, t.reward j (y j) := by
  by_cases h : ∃ j, (∃ i, t.inc i j (y j)) ∨ t.other j (y j)
  · obtain ⟨j,hj⟩ := h
    apply le_trans _ (single_le_sum (f := fun j => t.reward j (y j))
      (fun j _ => t.nonneg _ _) (mem_univ j))
    change 1 ≤ t.reward j (y j)
    rw [reward]
    have r := t.rest j (y j)
    rcases hj with hj|hj
    · rw [flag_yes hj];linarith [flag_nonneg (t.other j (y j))]
    · rw [flag_yes hj];linarith [flag_nonneg (∃ i, t.inc i j (y j))]
  have sideOK : side (w.m t.label.1) (y t.label.1) = t.label.2 := by
    by_contra e; exact h ⟨_,Or.inr ⟨rfl,e⟩⟩
  have game := t.optimal _ (w.allowed s t.label hy sideOK)
  have lower := recover_cost t.μ t.c (w.mean s)
    (fun j e => V (P.p-1) (y j-w.v s j e)) (w.value s (w.coeff s y)) (w.error s) y
    P.z_pos.le P.dz (fun i => (t.t i).mass)
    (fun i => (t.t i).lower a ha fix y hy near
      (fun j hj => h ⟨j,Or.inl ⟨i,hj⟩⟩)) game (w.approx s y hy)
  apply le_trans _ (sum_le_sum (f := fun j => t.residual j (y j)/t.ν)
    (fun _ _ => le_add_of_nonneg_left (add_nonneg (flag_nonneg _) (flag_nonneg _))))
  rw [← sum_div,one_le_div t.denom]
  unfold ν meanE residual
  exact lower

variable {d : State J}

omit [Nonempty J] in
theorem union_bound (h : Aligned s w d) (j : J) :
    (d.w j).avg (fun i => flag (∃ k, t.inc k j (d.center.u j i))) ≤
      Fintype.card t.A * (1/(s.N:ℝ)) := by
  obtain ⟨n,cuts⟩ := h.cuts
  apply le_trans ((d.w j).mono (g := fun i => ∑ k, flag (t.inc k j (d.center.u j i))) ?_)
  · rw [Law.sum]
    refine (sum_le_sum (g := fun _ => 1/(s.N:ℝ)) fun k _ => ?_).trans_eq (by simp)
    unfold inc
    rw [d.interval j _ _ (h.fine _ _) (h.fine _ _) (s.uniform (w.valid j) (t.k k j)).1.le,
      cuts.cdf,cuts.cdf]
    exact (s.uniform (w.valid j) (t.k k j)).2.le
  · intro i
    by_cases e : ∃ k, t.inc k j (d.center.u j i)
    · rw [flag_yes e]
      obtain ⟨k,hk⟩ := e
      refine le_trans (flag_yes hk).ge ?_
      exact single_le_sum (f := fun k => flag (t.inc k j (d.center.u j i)))
        (fun _ _ => flag_nonneg _) (mem_univ k)
    · rw [flag_no e];exact sum_nonneg fun _ _ => flag_nonneg _

omit [Nonempty J] in
theorem expectation (h : Aligned s w d) :
    ∑ j, (d.w j).avg (fun i => t.residual j (d.center.u j i)) = t.meanE := by
  obtain ⟨n,cuts⟩ := h.cuts
  unfold residual Ej meanE
  simp only [Law.sum,Law.scale,Dbar_eq]
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro e _
  unfold error Draft.Span.mem
  rw [Law.scale,d.interval j _ _ (h.left _ _) (h.right _ _) (w.C s j e).lt.le,
    cuts.cdf,cuts.cdf,mean,(w.valid j).correct,(w.valid j).correct]
  ring

theorem cost (small : Budget s) (h : Aligned s w d) :
    ∑ j, (d.w j).avg (fun i => t.reward j (d.center.u j i)) ≤ 3/4 := by
  have u := (sum_le_sum (s := univ) fun j _ => t.union_bound h j)
  simp only [sum_const,card_univ,nsmul_eq_mul] at u
  have cells : ∑ j, (d.w j).avg (fun i => flag (∃ k, t.inc k j (d.center.u j i))) ≤ 1/8 := by
    apply u.trans
    apply le_trans _ small
    have r : (Fintype.card t.A:ℝ) ≤ dim s + (2:ℝ) := by exact_mod_cast t.small
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right r (by positivity)) (by positivity)
  have sideCost : ∑ j, (d.w j).avg (fun i => flag (t.other j (d.center.u j i))) = 1/2 := by
    obtain ⟨_,c⟩ := h.cuts
    rw [sum_eq_single t.label.1]
    · simpa only [other,true_and] using
        c.median t.label.1 _ (w.valid t.label.1).median.property.2 (h.mid _) t.label.2
    · intro j _ hj; simp [other,hj,flag,Law.const]
    · simp
  have pp : t.meanE / t.ν ≤ 1/8 := by
    rw [div_le_iff₀ t.denom,ν];linarith [P.mu_pos]
  simp only [reward,Law.add,sum_add_distrib]
  have e : ∑ j, (d.w j).avg (fun i => t.residual j (d.center.u j i)/t.ν) = t.meanE/t.ν := by
    rw [← t.expectation h]
    simp only [Law.avg,← mul_div_assoc,← sum_div]
  rw [sideCost,e]
  linarith

end Ticket
end FixedPoint.RatGame.View
