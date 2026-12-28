import FixedPoint.PaperWalk
import FixedPoint.PaperMap

noncomputable section
open Finset Real
namespace FixedPoint.One.Paper

variable {A J : Type} [Fintype A] [Fintype J] (o : Operator J)

theorem bounded (x : J → ℝ) : dist₁ (o.eval x) 0 ≤ (Fintype.card J:ℝ) := by
  simpa [dist₁] using (sum_le_sum (s := univ) (g := fun _ : J => (1:ℝ))
    (fun j _ => (show |o.eval x j| ≤ 1 by rw [abs_of_nonneg (o.cube x j).1];exact (o.cube x j).2)))

theorem retainedMass {μ ν : Law A} {α p : ℝ}
    (eq : ∀ f : A → ℝ, p*ν.avg f = ∑ i,(if α ≤ μ.w i then μ.w i else 0)*f i)
    (ha : (Fintype.card A:ℝ)*α ≤ 1/4) (h : 0 < α) : 3/4 ≤ p := by
  have r := eq (fun _ => 1)
  simp only [Law.const,mul_one] at r
  have e (i) : μ.w i - α ≤ (if α ≤ μ.w i then μ.w i else 0) := by split <;> linarith
  have b := sum_le_sum (s := univ) fun i _ => e i
  rw [sum_sub_distrib,μ.total,sum_const,card_univ,nsmul_eq_mul,← r] at b
  linarith

theorem tail_test {μ ν : Law A} {α p R t : ℝ} (hα : 0 < α)
    (eq : ∀ f : A → ℝ, p*ν.avg f = ∑ i,(if α ≤ μ.w i then μ.w i else 0)*f i)
    (ht : 0 ≤ t) (ht' : t ≤ 1) (hr : 0 ≤ R)
    (z : A → J → ℝ) (hz : ∀ i, dist₁ (z i) 0 ≤ R)
    (bal : balanced o t μ z) (s : J → ℝ) (hs : ∀ j, |s j| ≤ 1) :
    p*ν.avg (fun i => ∑ j,residual o t (z i) j*s j) ≤
      Fintype.card A*α*(Fintype.card J+R) := by
  let f := fun i => ∑ j,residual o t (z i) j*s j
  have zero : μ.avg f = 0 := by
    unfold balanced at bal
    simp only [f,Law.sum,Law.right,bal,zero_mul,sum_const_zero]
  have hh (i) : -((Fintype.card J:ℝ)+R) ≤ f i := by
    have h₁ := dual_bound s hs (z i) 0
    have h₂ := dual_bound s hs 0 (o.eval (z i))
    rw [mul_one] at h₁
    rw [mul_one,symm] at h₂
    have h₃ : f i = -(∑ j,(z i j-(0:J → ℝ) j)*s j) -
        t*(∑ j,((0:J → ℝ) j-o.eval (z i) j)*s j) := by
      rw [← sum_neg_distrib,mul_sum,← sum_sub_distrib]
      exact sum_congr rfl fun j _ => by simp only [residual,Pi.zero_apply];ring
    linarith [hz i,mul_le_mul_of_nonneg_left (h₂.trans (bounded o _)) ht,
      mul_le_of_le_one_left (Nat.cast_nonneg (Fintype.card J) : 0 ≤ (Fintype.card J:ℝ)) ht']
  exact truncation hα eq (by positivity) hh zero

variable [Nonempty J] [DecidableEq J] (a : Plan)

structure Group where
  c : Cloud J
  small : Fintype.card c.A ≤ Fintype.card J+1
  grid : ∀ i, a.lattice (c.z i)
  span : ∀ u v : J → c.A, ∑ j, (clip (c.z (u j)) j-clip (c.z (v j)) j) ≤ 1/8
  test : ∀ s : J → ℝ, (∀ j, |s j| ≤ 1) →
    c.μ.avg (fun i => ∑ j,residual o 1 (c.z i) j*s j) + o.tolerance ≤ a.δ

def trim (z : Slot a o a.K) (hd : a.d = Fintype.card J) (he : a.Safe o.tolerance) :
    Group o a := by
  let c := z.c
  have sc : (Fintype.card c.A:ℝ) ≤ a.d+1 := by rw [hd];exact_mod_cast z.small
  obtain ⟨hz,ec,hc⟩ := a.cutoff
  have ha := mul_le_mul_of_nonneg_right sc hz.le
  let b := Machine.retain c.μ hz (ha.trans hc)
  let ν := b.val
  let r : Cloud J := ⟨ν.Support,ν.onSupport,fun i => c.z i.val⟩
  refine ⟨r,(Fintype.card_subtype_le _).trans z.small,fun i => z.grid i.val,?_,?_⟩
  · intro u v
    apply le_of_mul_le_mul_left _ a.eta
    refine (widths c.μ c.z a.eta hz (fun j => (u j).val) (fun j => (v j).val)
      (fun j => (b.property.1 _).mp (u j).property)
      (fun j => (b.property.1 _).mp (v j).property)).trans ?_
    rw [← hd]
    exact (add_le_add z.value le_rfl).trans a.width
  · intro s hs
    obtain ⟨p,_,eq⟩ := b.property.2
    have hsmall : (Fintype.card c.A:ℝ)*a.ζ ≤ 1/4 := ha.trans (by
      have pos := a.dp
      have t := a.diameter.1
      linarith [mul_le_mul_of_nonneg_left t (by positivity : 0 ≤ (a.d+1)*a.ζ),
        a.small])
    have hp := retainedMass eq hsmall hz
    have bound : (Fintype.card c.A:ℝ)*a.ζ*(Fintype.card J+a.K*a.h) ≤ a.δ/4 := by
      rw [← hd]
      exact (mul_le_mul_of_nonneg_right ha (by linarith [a.diameter.1] : 0 ≤ a.D)).trans_eq ec
    have tt := a.advance a.K
    have g := (tail_test o hz eq tt.1 (tt.2.1.trans tt.2.2.1)
      (mul_nonneg (Nat.cast_nonneg _) a.step.1.le) c.z z.radius z.balance s hs).trans bound
    have h : ν.avg (fun i => ∑ j,residual o (a.time a.K) (c.z i) j*s j) ≤ a.δ/3 :=
      le_of_mul_le_mul_left (g.trans (by nlinarith [a.pos])) (by linarith : 0 < p)
    let f := fun t i => ∑ j,residual o t (c.z i) j*s j
    have hl (i) : f 1 i ≤ f (a.time a.K) i + a.δ/2 := by
      have e : f 1 i - f (a.time a.K) i =
          (1-a.time a.K)*∑ j,(o.eval (c.z i) j-(0:J → ℝ) j)*s j := by
        unfold f
        rw [← sum_sub_distrib,mul_sum]
        exact sum_congr rfl fun j _ => by simp only [residual,Pi.zero_apply];ring
      have m := dual_bound s hs (o.eval (c.z i)) 0
      rw [mul_one] at m
      have t := mul_le_mul_of_nonneg_left (m.trans (bounded o _)) (a.gap_pos a.K).le
      rw [← hd] at t
      linarith [t.trans a.finalGap]
    have l := ν.mono hl
    rw [Law.add,Law.const] at l
    change (∑ i : ν.Support, ν.w i * f 1 i.val) + o.tolerance ≤ a.δ
    rw [ν.sum_support (f 1)]
    change ν.avg (f (a.time a.K)) ≤ _ at h
    linarith [he.2.2,a.pos]

end FixedPoint.One.Paper
