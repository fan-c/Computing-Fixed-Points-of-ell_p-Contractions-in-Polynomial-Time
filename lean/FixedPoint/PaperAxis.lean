import FixedPoint.Profiles

noncomputable section
open Finset Real
namespace FixedPoint.One.Paper

/-- A continuous piecewise-affine CDF on the whole axis, used on [0,1].
The extension beyond that interval is irrelevant to the algorithm. -/
structure Axis where
  marks : Finset ℝ
  F : ℝ → ℝ
  zero : F 0 = 0
  one : F 1 = 1
  mono : Monotone F
  affine : ∀ u v, u ≤ v → (∀ z ∈ marks, z ≤ u ∨ v ≤ z) →
    ∃ c : ℝ, ∀ x, u ≤ x → x ≤ v → F x - F u = c*(x-u)

structure Interval where
  l : ℝ
  r : ℝ
  low : 0 ≤ l
  order : l ≤ r
  high : r ≤ 1

def Interval.inside (I D : Interval) : Prop := D.l ≤ I.l ∧ I.r ≤ D.r
def Interval.project (I : Interval) (x : ℝ) := max I.l (min I.r x)

theorem Interval.stable (I : Interval) {x : ℝ} (l : I.l ≤ x) (r : x ≤ I.r) :
    I.project x = x := by simp [project,min_eq_right r,max_eq_right l]

namespace Axis
variable (p : Axis)

def start : Axis where
  marks := ∅
  F x := x
  zero := rfl
  one := rfl
  mono := monotone_id
  affine _ _ _ _ := ⟨1,by simp⟩

def mass (I : Interval) := p.F I.r-p.F I.l

theorem nonneg (I : Interval) : 0 ≤ p.mass I := sub_nonneg.mpr (p.mono I.order)

theorem upper (I : Interval) : p.mass I ≤ 1 := by
  unfold mass
  linarith [p.mono I.low,p.mono I.high,p.zero,p.one]

theorem norm_pos (I : Interval) : 0 < 1+p.mass I := by linarith [p.nonneg I]

/-- One old CDF read plus the cached endpoint values. -/
def extra (I : Interval) (x : ℝ) :=
  if x ≤ I.l then 0 else if I.r ≤ x then p.mass I else p.F x - p.F I.l

theorem extra_eq (I : Interval) (x : ℝ) :
    p.extra I x = p.F (I.project x)-p.F I.l := by
  unfold extra
  split
  · next h => simp [Interval.project,max_eq_left ((min_le_right I.r x).trans h)]
  · next h =>
    split
    · next g => simp [mass,Interval.project,min_eq_left g,max_eq_right I.order]
    · next g => rw [I.stable (le_of_not_ge h) (le_of_not_ge g)]

theorem extra_mono (I : Interval) : Monotone (p.extra I) := by
  intro x y h
  rw [extra_eq,extra_eq]
  exact sub_le_sub (p.mono (max_le_max le_rfl (min_le_min le_rfl h))) le_rfl

/-- Double the unnormalized density on the actual returned interval. -/
def update (I : Interval) : Axis where
  marks := insert I.l (insert I.r p.marks)
  F x := (p.F x+p.extra I x)/(1+p.mass I)
  zero := by simp [extra,I.low,p.zero]
  one := by
    rw [p.one,extra_eq,Interval.project,min_eq_left I.high,max_eq_right I.order]
    exact div_self (p.norm_pos I).ne'
  mono _ _ h := div_le_div_of_nonneg_right (add_le_add (p.mono h) (p.extra_mono I h))
    (p.norm_pos I).le
  affine u v huv cuts := by
    obtain ⟨c,hc⟩ := p.affine u v huv (fun z hz => cuts z (by simp [hz]))
    have more : ∃ b : ℝ, ∀ x, u ≤ x → x ≤ v → p.extra I x - p.extra I u = b*(x-u) := by
      rcases cuts I.l (by simp) with l|l
      · rcases cuts I.r (by simp) with h|h
        · refine ⟨0,fun x hx _ => ?_⟩
          simp [extra_eq,Interval.project,min_eq_left h,min_eq_left (h.trans hx)]
        · refine ⟨c,fun x hx hy => ?_⟩
          rw [extra_eq,extra_eq,I.stable (l.trans hx) (hy.trans h),I.stable l (huv.trans h)]
          linarith [hc x hx hy]
      · exact ⟨0,fun x _ hx => by simp [extra,hx.trans l,huv.trans l]⟩
    obtain ⟨b,hb⟩ := more
    exact ⟨(c+b)/(1+p.mass I),fun x hx hy => by
      rw [← sub_div,div_mul_eq_mul_div,add_mul,← hc x hx hy,← hb x hx hy];ring⟩

theorem tally (I : Interval) : (p.update I).marks.card ≤ p.marks.card+2 :=
  (card_insert_le _ _).trans (Nat.succ_le_succ (card_insert_le _ _))

theorem payment (I C : Interval) :
    (p.update I).mass C = (p.mass C+(p.extra I C.r-p.extra I C.l))/(1+p.mass I) := by
  simp only [mass,update,← sub_div]
  ring

theorem gain (I C : Interval) :
    p.mass C/(1+p.mass I) ≤ (p.update I).mass C := by
  rw [payment]
  exact div_le_div_of_nonneg_right
    (le_add_of_nonneg_right (sub_nonneg.mpr (p.extra_mono I C.order))) (p.norm_pos I).le

theorem doubled (I C : Interval) (h : C.inside I) :
    (p.update I).mass C = 2*p.mass C/(1+p.mass I) := by
  rw [payment,extra_eq,extra_eq,I.stable (h.1.trans C.order) h.2,
    I.stable h.1 (C.order.trans h.2)]
  unfold mass
  ring

end Axis

end FixedPoint.One.Paper
