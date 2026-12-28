import Machine.BitGame

/-! The signed controller rounds only the equalizing coefficient of
Lebesgue measure in the rank. The true law and both box ends stay exact. -/
noncomputable section
open Finset Real
namespace FixedPoint.Bits.Signed
open One One.Paper

structure Raw where
  p : Axis
  Z : ℝ
  one : 1 ≤ Z

namespace Raw
variable (a : Raw)

def start : Raw := ⟨Axis.start,1,le_rfl⟩
def step (I : Interval) : Raw :=
  ⟨a.p.update I,a.Z*(1+a.p.mass I),
    one_le_mul_of_one_le_of_one_le a.one (le_add_of_nonneg_right (a.p.nonneg I))⟩

def s := (⌈2*a.Z⌉₊:ℝ)/2

theorem pos : 0 < a.Z := zero_lt_one.trans_le a.one
theorem bounds : a.Z ≤ a.s ∧ a.s ≤ 3/2*a.Z := by
  unfold s
  constructor
  · linarith [Nat.le_ceil (2*a.Z)]
  · linarith [a.one,Nat.ceil_lt_add_one (show 0 ≤ 2*a.Z by linarith [a.one])]

theorem total : 0 < a.s+a.Z := by linarith [a.bounds.1,a.pos]

def proxy : Axis where
  marks := a.p.marks
  F x := ((a.s-a.Z)*x+2*a.Z*a.p.F x)/(a.s+a.Z)
  zero := by simp [a.p.zero]
  one := by rw [a.p.one,div_eq_iff a.total.ne'];ring
  mono := by
    intro x y h
    exact div_le_div_of_nonneg_right (add_le_add
      (mul_le_mul_of_nonneg_left h (sub_nonneg.mpr a.bounds.1))
      (mul_le_mul_of_nonneg_left (a.p.mono h) (by linarith [a.pos]))) a.total.le
  affine := by
    intro x y h m
    obtain ⟨q,hq⟩ := a.p.affine x y h m
    refine ⟨((a.s-a.Z)+2*a.Z*q)/(a.s+a.Z),fun z u v => ?_⟩
    rw [← sub_div,div_mul_eq_mul_div]
    congr 1
    linear_combination 2*a.Z * hq z u v

theorem equation (x : ℝ) :
    a.proxy.rank x * (a.s+a.Z) = a.s*x + a.Z*a.p.F x := by
  simp only [Axis.rank,proxy]
  field_simp [a.total.ne']
  ring

theorem mass (I : Interval) : a.p.mass I ≤ 5/4*a.proxy.mass I := by
  have u : a.p.mass I*(a.s+a.Z) ≤ a.p.mass I*(5/2*a.Z) :=
    mul_le_mul_of_nonneg_left (by linarith [a.bounds.2]) (a.p.nonneg I)
  have m := mul_nonneg (sub_nonneg.mpr a.bounds.1) (sub_nonneg.mpr I.order)
  simp only [Axis.mass,proxy] at u ⊢
  rw [← sub_div,← mul_div_assoc,le_div_iff₀ a.total]
  linarith

end Raw

variable {J : Type} [Fintype J] [Nonempty J] {P : Input J} {Y : Feed P}
  (z : J → Raw)
def axes (j : J) := (z j).p
def mode (j : J) := (z j).proxy
def next (I : J → Interval) (j : J) := (z j).step (I j)

variable (b : Group (transformed Y (mode z)) (plan P))

theorem cheap : ∑ j, (z j).p.mass (b.box j) ≤ 5/16 := by
  have h := sum_le_sum (s:=univ) fun j _ => (z j).mass (b.box j)
  rw [← mul_sum] at h
  exact h.trans ((mul_le_mul_of_nonneg_left b.cheap (by norm_num : (0:ℝ) ≤ 5/4)).trans
    (by norm_num))

theorem growth (C : J → Interval) (hit : ∃ i, (C i).inside (b.box i)) :
    rexp (1/3) * weight (axes z) C ≤ weight (axes (next z b.box)) C := by
  classical
  obtain ⟨i,hi⟩ := hit
  have hn := prod_pos (s := univ) fun j _ => (z j).p.norm_pos (b.box j)
  have e : (∏ j, (1+(z j).p.mass (b.box j))) ≤ rexp (5/16) := by
    refine (prod_le_prod (fun j _ => ((z j).p.norm_pos _).le)
      (g := fun j => rexp ((z j).p.mass (b.box j))) (fun j _ => ?_)).trans ?_
    · rw [add_comm];exact Real.add_one_le_exp _
    · rw [← Real.exp_sum,Real.exp_le_exp];exact cheap z b
  have h : rexp (1/3) * (∏ j, (1+(z j).p.mass (b.box j))) ≤ 2 := by
    refine (mul_le_mul_of_nonneg_left e (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add,← Real.le_log_iff_exp_le (by norm_num : (0:ℝ)<2)]
    linarith [Real.log_two_gt_d9]
  let m := fun j => if j = i then (2:ℝ) else 1
  have pm : ∏ j,m j = 2 := by simp [m]
  refine le_trans (b := ∏ j, (m j*(z j).p.mass (C j)/(1+(z j).p.mass (b.box j)))) ?_ ?_
  · unfold weight
    rw [prod_div_distrib,prod_mul_distrib,pm,le_div_iff₀ hn,mul_right_comm]
    exact mul_le_mul_of_nonneg_right h (prod_nonneg fun j _ => (z j).p.nonneg _)
  apply prod_le_prod
  · intro j _
    exact div_nonneg (mul_nonneg (by unfold m;split <;> norm_num) ((z j).p.nonneg _))
      ((z j).p.norm_pos _).le
  intro j _
  by_cases g : j = i
  · subst j;simp [m,next,axes,Raw.step,(z i).p.doubled _ _ hi]
  · simpa [m,g,next,axes,Raw.step] using (z j).p.gain (b.box j) (C j)


theorem advance {t : ℕ} (l : Live P (axes z) t) (fail : b.missed) :
    Live P (axes (next z b.box)) (t+1) where
  size j := ((z j).p.tally _).trans (by unfold axes at *;linarith [l.size j])
  mass v hv hf := by
    have h := mul_le_mul_of_nonneg_left (l.mass v hv hf) (Real.exp_pos (1/3)).le
    rw [← mul_assoc,← Real.exp_add] at h
    rw [Nat.cast_succ,show ((t:ℝ)+1)/3 = 1/3+t/3 by ring]
    exact h.trans (growth z b _ (b.progress fail v hv hf))

end FixedPoint.Bits.Signed
