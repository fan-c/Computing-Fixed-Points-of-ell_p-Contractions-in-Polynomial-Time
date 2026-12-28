import FixedPoint.OpConventions

/-! The bit variant keeps the exact intervals and continuous profile. Only
the finite branch's per-round reward is quantized, before multiplication. -/
noncomputable section
open Finset Real
namespace FixedPoint.RatGame
open View
variable {J : Type} [Fintype J] [Nonempty J] {P : Data J}

def Room (s : Scale (P.p-1) P.z) :=
  (Fintype.card J:ℝ)*(((dim s:ℝ)+2)*(1/(s.N:ℝ))) ≤ 5/48

namespace Design
variable (P : Data J)

theorem slack : Room (scale P) := by
  let d := (Fintype.card J:ℝ)
  let n := (Fintype.card (scale P).Mark:ℝ)
  have hd : 1 ≤ d := Problem.d_one (J := J)
  have a := Rpos P
  have l := Lpos P
  have hr : 1 ≤ (R P:ℝ) := by linarith [(factor P).1]
  have ll : 96*d^3*S P*width P ≤ L P := Nat.le_ceil _
  have ll' := mul_le_mul_of_nonneg_right ll a.le
  have u := mul_le_mul_of_nonneg_left (show n ≤ 4*(R P:ℝ)*width P from mark_size P)
    (show 0 ≤ 24*d^3*S P by positivity)
  have small : 96*d ≤ (L P:ℝ)*R P := (lower P).2.2.trans (le_mul_of_one_le_right l.le hr)
  have dim_eq : (dim (scale P):ℝ) = d*2*(d*(n*S P)) := by
    simp only [dim,Key,Hyp,Coord,S,Fintype.card_prod,Fintype.card_bool,Nat.cast_mul,Nat.cast_ofNat]
    rfl
  unfold Room
  rw [dim_eq]
  change d*((d*2*(d*(n*S P))+2)*(1/(↑(L P*R P:ℕ):ℝ))) ≤ 5/48
  rw [Nat.cast_mul,← mul_assoc,← mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity)
    (by norm_num : (0:ℝ) < 48)]
  linarith

end Design

namespace View.Ticket

variable [DecidableEq J] {s : Scale (P.p-1) P.z} {b d : State J}
    {w : View b} (t : w.Ticket s)

theorem room_cost (small : Room s) (h : Aligned s w d) :
    ∑ j, (d.w j).avg (fun i => t.reward j (d.center.u j i)) ≤ 35/48 := by
  have u := (sum_le_sum (s := univ) fun j _ => t.union_bound h j)
  simp only [sum_const,card_univ,nsmul_eq_mul] at u
  have cells : ∑ j, (d.w j).avg (fun i => flag (∃ k, t.inc k j (d.center.u j i))) ≤ 5/48 := by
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

def rate (J : Type) [Fintype J] : ℝ := 64*Fintype.card J

omit [DecidableEq J] in
theorem rate_pos : 0 < rate J := by unfold rate;positivity

def prize (j : J) (x : ℝ) := (⌈rate J * t.reward j x⌉₊:ℝ)/rate J

theorem round_prize (j : J) (x : ℝ) :
    t.reward j x ≤ t.prize j x ∧ t.prize j x ≤ t.reward j x + 1/rate J := by
  have r : 0 < rate J := rate_pos
  unfold prize
  rw [le_div_iff₀ r,div_le_iff₀ r,add_mul,div_mul_cancel₀ _ r.ne',mul_comm (t.reward j x)]
  exact ⟨Nat.le_ceil _,(Nat.ceil_lt_add_one (mul_nonneg r.le (t.nonneg j x))).le⟩

theorem rounded_nonneg (j : J) (x : ℝ) : 0 ≤ t.prize j x :=
  (t.nonneg j x).trans (t.round_prize j x).1

theorem rounded_cover {a y : J → ℝ} (ha : InCube a) (fix : P.F a = a)
    (hy : InCube y) (near : P.close a y) : 1 ≤ ∑ j, t.prize j (y j) :=
  (t.cover ha fix hy near).trans (sum_le_sum fun _ _ => (t.round_prize _ _).1)

theorem rounded_cost (small : Room s) (h : Aligned s w d) :
    ∑ j, (d.w j).avg (fun i => t.prize j (d.center.u j i)) ≤ 3/4 := by
  have u := sum_le_sum (s:=univ) (fun j _ => (d.w j).mono
    (fun i => (t.round_prize j (d.center.u j i)).2))
  apply u.trans
  simp only [Law.add,Law.const,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul]
  have z : (Fintype.card J:ℝ)*(1/rate J) = 1/64 := by
    unfold rate;field_simp
  rw [z]
  linarith [t.room_cost small h]

theorem reward_bound (j : J) (x : ℝ) : t.reward j x ≤ 2 + 4/P.μ := by
  have a (g : Prop) : flag g ≤ 1 := by unfold flag;split <;> norm_num
  have he (e) : w.error s j e x ≤ 2 := by
    let C := w.C s j e
    have u : C.b-C.a ∈ Set.Icc (0:ℝ) 1 :=
      ⟨sub_nonneg.mpr C.lt.le,by linarith [C.lo,C.hi]⟩
    have o := (envelope s.shape.hr s.m u).2.1
    have f := Real.rpow_le_one u.1 u.2 s.shape.hr.le
    have hv : w.height s j e ≤ 2 := max_le (by linarith [P.z_pos]) (by norm_num)
    exact (mul_le_of_le_one_right (le_max_right _ _) (a _)).trans hv
  have v : t.residual j x ≤ 2 := by
    unfold residual Ej
    refine (sum_le_sum (s:=univ) (fun e _ =>
      mul_le_mul_of_nonneg_left (he e) (cbar_nonneg t.μ t.c j e))).trans ?_
    rw [← sum_mul]
    apply mul_le_of_le_one_left (by norm_num)
    unfold cbar
    rw [← Law.sum]
    exact t.μ.le fun i => (t.t i).mass j
  have q : t.residual j x/t.ν ≤ 4/P.μ := by
    rw [div_le_div_iff₀ t.denom P.mu_pos,ν]
    nlinarith [t.positive,P.mu_pos]
  unfold reward
  exact add_le_add ((add_le_add (a _) (a _)).trans (by norm_num)) q

end View.Ticket
end FixedPoint.RatGame
