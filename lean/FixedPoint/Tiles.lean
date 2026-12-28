import FixedPoint.Parameters
import FixedPoint.Problem

/-! Geometry of the common polynomial, the terminal convention, and median signs. -/
noncomputable section
namespace FixedPoint

structure Tile where
  c : ℝ
  h : ℝ
  inCube : c ∈ Set.Icc (0:ℝ) 1
  pos : 0 < h
  last : Prop

def Tile.z (C : Tile) (v : ℝ) := (v-C.c)/C.h
def Tile.fits (C : Tile) (v : ℝ) := |v-C.c| ≤ C.h
def Tile.W (C : Tile) (B u : ℝ) := window B C.c C.h u C.last
def Tile.small (C : Tile) (B r ζ : ℝ) := C.last → (B * (2*C.h))^r ≤ ζ
def Tile.block (C : Tile) (B r u : ℝ) (S : ℕ) := Phi B r C.c C.h u S
def Tile.gap (C : Tile) (m : ℝ) := |m-C.c| - C.h
def Tile.scale (C : Tile) (m r : ℝ) := by
  classical exact if C.last then (0:ℝ) else (C.gap m)^r/2

def side (m u : ℝ) : Bool := decide (m < u)
def sgnSide (b : Bool) : ℝ := if b then 1 else -1

def Tile.wellSpaced (C : Tile) (K m : ℝ) := ¬C.last → K*(2*C.h) ≤ C.gap m

theorem dist_one {u v : ℝ} (hu : u ∈ Set.Icc (0:ℝ) 1) (hv : v ∈ Set.Icc (0:ℝ) 1) :
    |u-v| ≤ 1 := by
  rw [abs_le]
  constructor <;> linarith [hu.1,hu.2,hv.1,hv.2]

theorem Tile.z_bound {C : Tile} {v : ℝ} (hf : C.fits v) : |C.z v| ≤ 1 := by
  rw [z, abs_div, abs_of_pos C.pos, div_le_iff₀ C.pos, one_mul]
  exact hf

theorem Tile.small_of_depth {C : Tile} {B r ζ : ℝ} (hb : 0 < B)
    (hr : 0 < r) (hz : 0 < ζ)
    (ht : C.last → 2*C.h ≤ (1/2:ℝ)^Params.depth B r ζ) : C.small B r ζ := by
  intro ht'
  exact (Real.rpow_le_rpow (mul_nonneg hb.le (by linarith [C.pos]))
    (mul_le_mul_of_nonneg_left (ht ht') hb.le) hr.le).trans (Params.depth_ok hb hz hr)

theorem Tile.pointwise {C : Tile} {B r ζ u v : ℝ} {S : ℕ}
    (hr : 0 < r) (hB : 4*(r+1) ≤ B) (hS : (1/2:ℝ)^S ≤ ζ)
    (hs : C.small B r ζ) (hf : C.fits v)
    (hu : u ∈ Set.Icc (0:ℝ) 1) (hv : v ∈ Set.Icc (0:ℝ) 1) :
    |V r (u-v) - (C.block B r u S).eval S (C.z v)| ≤
      ζ + (B*(2*C.h))^r * flag (C.W B u) := by
  have eq : C.c + C.h*C.z v = v := by
    unfold z
    rw [mul_div_cancel₀ _ C.pos.ne']; ring
  have h := local_error hr hB C.pos (z_bound hf)
    (show |u-(C.c + C.h*C.z v)| ≤ 1 by rw [eq]; exact dist_one hu hv) hS hs
  rw [eq] at h
  exact h

theorem Tile.scale_nonneg {C : Tile} {K m : ℝ} (hk : 0 < K) (hs : C.wellSpaced K m)
    (r : ℝ) : 0 ≤ C.scale m r := by
  unfold scale
  split
  · exact le_rfl
  · next h => exact div_nonneg (Real.rpow_nonneg
      ((mul_nonneg hk.le (by linarith [C.pos])).trans (hs h)) _) (by norm_num)

theorem Tile.coarse {C : Tile} {B K m r u : ℝ}
    (hb : 0 < B) (hk : 0 < K) (hr : 0 < r) (hs : C.wellSpaced K m) :
    (B*(2*C.h))^r * flag (C.W B u) ≤
      (2*(B/K)^r)*C.scale m r * flag (C.W B u) := by
  by_cases h : C.last
  · have hx : ¬ C.W B u := fun p => p.1 h
    rw [flag_no hx, mul_zero, mul_zero]
  · rw [scale, if_neg h]
    exact mul_le_mul_of_nonneg_right
      (Params.scale_error hb hk (by linarith [C.pos]) hr (hs h)) (flag_nonneg _)

theorem Tile.median {C : Tile} {B K m r u : ℝ} (hr : 0 < r)
    (hB : 4*(r+1) ≤ B) (hk : B ≤ K) (hs : C.wellSpaced K m)
    (hn : ¬C.last) (hdiff : side m u ≠ side m C.c) (S : ℕ) :
    (C.block B r u S).forced (sgnSide (side m u)) (C.scale m r) := by
  have hp := C.pos
  have hb : 0 < B := by linarith
  have hgap : B*C.h < C.gap m := by
    nlinarith [hs hn, mul_le_mul_of_nonneg_right hk hp.le]
  have hg : 0 ≤ C.gap m := (mul_pos hb hp).le.trans hgap.le
  have haux : C.gap m ≤ |u-C.c| ∧
      ((sgnSide (side m u) = 1 ∧ C.c ≤ u) ∨
       (sgnSide (side m u) = -1 ∧ u < C.c)) := by
    unfold side at hdiff ⊢
    by_cases hu : m < u
    · have hc : C.c ≤ m := le_of_not_gt fun h => hdiff (by simp [hu,h])
      rw [gap, abs_of_nonneg (sub_nonneg.mpr hc),
        abs_of_nonneg (sub_nonneg.mpr (hc.trans hu.le))]
      exact ⟨by linarith, Or.inl ⟨by simp [sgnSide, hu], by linarith⟩⟩
    · have hc : m < C.c := Classical.byContradiction fun h => hdiff (by simp [hu,h])
      rw [gap, abs_of_neg (sub_neg.mpr hc), abs_of_neg (sub_neg.mpr (by linarith))]
      exact ⟨by linarith, Or.inr ⟨by simp [sgnSide, hu], by linarith⟩⟩
  rw [scale, if_neg hn]
  exact phi_forced hr hB hp (hgap.trans_le haux.1) hg haux.1 haux.2 S

end FixedPoint
