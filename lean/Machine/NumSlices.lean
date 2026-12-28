import Machine.SimOrderedResult

/-! Exact integral on the *stored* intervals. The endpoints, heights,
and selected root may all be rational. No search over a dyadic mesh. -/
noncomputable section
namespace FixedPoint.Online.Proof.Slices
open Finset Bits

structure Curve (m : ℕ) where
  e : ℕ → ℝ
  u : ℕ → ℝ
  first : e 0 = 0
  last : e m = 1
  step : ∀ j, j < m → e j < e (j+1)
  positive : ∀ j, j < m → 0 < u j

variable {m i j w : ℕ} (c : Curve m) {b x : ℝ}
def Curve.area (x : ℝ) := ∑ j ∈ range m, c.u j * max 0 (min x (c.e (j+1))-c.e j)
def Curve.cdf (b x : ℝ) := c.area x + b*x

theorem Curve.ordered (h : i ≤ j) (k : j ≤ m) : c.e i ≤ c.e j := by
  induction j, h using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih => exact (ih (by omega)).trans (c.step j k).le

theorem Curve.inside (h : i ≤ m) : c.e i ∈ Set.Icc (0:ℝ) 1 :=
  ⟨c.first ▸ c.ordered (Nat.zero_le i) h,c.last ▸ c.ordered h le_rfl⟩

theorem Curve.zero : c.cdf b 0 = 0 := by
  simp only [cdf,mul_zero,add_zero,area]
  apply sum_eq_zero
  intro k hk
  have h := c.inside (i:=k) (mem_range.mp hk).le
  rw [max_eq_left (sub_nonpos.mpr ((min_le_left _ _).trans h.1)),mul_zero]

theorem Curve.segment (hi : i < m) (lo : c.e i ≤ x) (hi' : x ≤ c.e (i+1)) :
    c.cdf b x - c.cdf b (c.e i) = (c.u i + b)*(x - c.e i) := by
  have d : c.area x - c.area (c.e i) = c.u i * (x-c.e i) := by
    unfold area
    rw [← sum_sub_distrib,sum_eq_single_of_mem i (mem_range.mpr hi)]
    · rw [min_eq_left hi',min_eq_left (c.step i hi).le,sub_self,max_self,
        mul_zero,sub_zero,max_eq_right (sub_nonneg.mpr lo)]
    intro j hj ne
    have hj' := mem_range.mp hj
    rcases lt_or_gt_of_ne ne with h|h
    · have z := c.ordered (i:=j+1) (j:=i) h hi.le
      rw [min_eq_right (z.trans lo),min_eq_right z,sub_self]
    · have z := c.ordered (i:=i+1) (j:=j) h hj'.le
      rw [max_eq_left (sub_nonpos.mpr ((min_le_left _ _).trans (hi'.trans z))),
        max_eq_left (sub_nonpos.mpr ((min_le_left _ _).trans (lo.trans (hi'.trans z)))),
        sub_self]
  unfold cdf
  linear_combination d

theorem Curve.increasing (hb : 0 ≤ b) {y : ℝ} (le : x ≤ y) : c.cdf b x ≤ c.cdf b y := by
  refine add_le_add (sum_le_sum ?_) (mul_le_mul_of_nonneg_left le hb)
  intro j hj
  exact mul_le_mul_of_nonneg_left (max_le_max le_rfl
    (sub_le_sub (min_le_min le le_rfl) le_rfl)) (c.positive j (mem_range.mp hj)).le

theorem Curve.test (hb : 0 ≤ b) (hi : i < m) (_lo : c.e i ≤ x) (endX : x ≤ 1) :
    c.cdf b x - c.cdf b (c.e i) ≤ (c.u i + b)*(c.e (i+1)-c.e i) ↔ x ≤ c.e (i+1) := by
  rw [← c.segment (b:=b) hi (c.step i hi).le le_rfl,sub_le_sub_iff_right]
  refine ⟨fun h => le_of_not_gt fun z => ?_,c.increasing hb⟩
  have k : i+1 < m := by
    by_contra! y
    rw [show i+1=m by omega,c.last] at z
    exact endX.not_gt z
  let y := min x (c.e (i+1+1))
  have v : c.e (i+1) < y := lt_min z (c.step _ k)
  have a := (c.increasing hb (show y ≤ x from min_le_left _ _)).trans h
  have d := c.segment (b:=b) k v.le (show y ≤ _ from min_le_right _ _)
  exact (not_lt_of_ge a) (sub_pos.mp (d.symm ▸ mul_pos (add_pos_of_pos_of_nonneg
    (c.positive _ k) hb) (sub_pos.mpr v)))

structure Width (w : ℕ) : Prop where
  edges : ∀ j, j ≤ m → Short w (c.e j)
  heights : ∀ j, j < m → Short w (c.u j)

theorem widthMin {x y : ℝ} (p : Short w x) (q : Short w y) : Short w (min x y) := by
  rcases le_total x y with h|h
  · rwa [min_eq_left h]
  · rwa [min_eq_right h]

theorem widthPos {x : ℝ} (p : Short w x) : Short w (max 0 x) := by
  rcases le_total 0 x with h|h
  · rwa [max_eq_right h]
  · rw [max_eq_left h]; exact Bits.zero.up (Nat.zero_le _)

variable {c}
theorem Width.area (h : Width c w) (s : Short w x) :
    Short (m*(3*w+2)) (c.area x) := by
  unfold Curve.area
  simpa only [card_range] using
    (Short.sum (range m) (fun j => c.u j * max 0 (min x (c.e (j+1))-c.e j))
      (n:=3*w+1) (fun j hj => by
        have l := mem_range.mp hj
        exact ((h.heights _ l).mul (widthPos ((widthMin s (h.edges _ l)).sub
          (h.edges j l.le)))).up (by omega)))

end FixedPoint.Online.Proof.Slices
