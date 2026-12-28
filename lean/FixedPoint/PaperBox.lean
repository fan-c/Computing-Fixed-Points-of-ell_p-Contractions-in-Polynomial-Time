import FixedPoint.PaperTrim

noncomputable section
open Finset Real
namespace FixedPoint.One.Paper

variable {J : Type} [Fintype J] [Nonempty J] {P : Input J}
  {Y : Feed P} {w : J → Axis} (b : Group (transformed Y w) (plan P))

def ρ (P : Input J) := (plan P).δ / Fintype.card J

theorem radius (P : Input J) : 0 < ρ P ∧ ρ P ≤ 1 ∧ Fintype.card J * ρ P = (plan P).δ := by
  have h : 1 ≤ (Fintype.card J:ℝ) := by exact_mod_cast Fintype.card_pos
  unfold ρ
  exact ⟨div_pos (plan P).pos (by linarith), (div_le_iff₀ (by linarith)).mpr
    (by linarith [(plan P).small]), mul_div_cancel₀ _ (by linarith)⟩

def target (P : Input J) (v : J → ℝ) (hv : InCube v) (j : J) : Interval :=
  ⟨max 0 (v j-ρ P), min 1 (v j+ρ P), le_max_left _ _, by
    obtain ⟨hl,hu⟩ := hv j
    have h := (radius P).1
    exact max_le (le_min (by norm_num) (by linarith)) (le_min (by linarith) (by linarith)),
    min_le_left _ _⟩

theorem initial (P : Input J) (v : J → ℝ) (hv : InCube v) (j : J) :
    ρ P ≤ Axis.start.mass (target P v hv j) := by
  change ρ P ≤ min 1 (v j+ρ P)-max 0 (v j-ρ P)
  obtain ⟨hl,hu⟩ := hv j
  obtain ⟨hp,hq,_⟩ := radius P
  rw [le_sub_iff_add_le,add_max]
  exact max_le (le_min (by linarith) (by linarith)) (le_min (by linarith) (by linarith))

namespace Group

def x (i : b.c.A) := physical w (b.c.z i)
def lo (j : J) := Machine.minimum b.c.μ (fun i => b.x i j)
def hi (j : J) := Machine.minimum b.c.μ (fun i => -b.x i j)

theorem cube (i : b.c.A) : InCube (b.x i) := physical_cube _ _

def box (j : J) : Interval :=
  ⟨b.x (b.lo j).val j, b.x (b.hi j).val j, (b.cube _ j).1,
    (b.lo j).property _, (b.cube _ j).2⟩

def nextAxis (j : J) := (w j).update (b.box j)

theorem cheap : ∑ j, (w j).mass (b.box j) ≤ 1/4 := by
  have h := b.span (fun j => (b.hi j).val) (fun j => (b.lo j).val)
  refine le_trans (b := 2 * ∑ j, (clip (b.c.z (b.hi j).val) j -
      clip (b.c.z (b.lo j).val) j)) ?_ (by linarith)
  rw [mul_sum]
  apply sum_le_sum
  intro j _
  rw [← rank_exact w _ j,← rank_exact w _ j]
  change (w j).F (b.box j).r - (w j).F (b.box j).l ≤
    2*((w j).rank (b.box j).r - (w j).rank (b.box j).l)
  unfold Axis.rank
  linarith [(b.box j).order]

theorem avoid (j : J) (I : Interval) (h : ¬ I.inside (b.box j)) :
    ∃ y s : ℝ, I.l ≤ y ∧ y ≤ I.r ∧ |s| ≤ 1 ∧ ∀ i,
    (y-b.x i j)*s = |y-b.x i j| ∧ (clip (b.c.z i) j = 0 → 0 ≤ s) ∧
      (clip (b.c.z i) j = 1 → s ≤ 0) := by
  by_cases h0 : I.l < (b.box j).l
  · refine ⟨I.l,-1,le_rfl,I.order,by norm_num,fun i => ?_⟩
    have lt : I.l < b.x i j := h0.trans_le ((b.lo j).property i)
    refine ⟨by rw [abs_of_neg (sub_neg.mpr lt)]; ring,fun e => ?_,fun _ => by norm_num⟩
    have z : b.x i j = 0 := (w j).ordered.injective
      ((rank_exact w _ j).trans (e.trans (w j).ends.1.symm))
    linarith [I.low]
  have h1 := lt_of_not_ge (fun h1 => h ⟨le_of_not_gt h0,h1⟩)
  refine ⟨I.r,1,I.order,le_rfl,by norm_num,fun i => ?_⟩
  have lt : b.x i j < I.r := lt_of_le_of_lt (neg_le_neg_iff.mp ((b.hi j).property i)) h1
  refine ⟨by rw [abs_of_pos (sub_pos.mpr lt),mul_one],fun _ => by norm_num,fun e => ?_⟩
  have z : b.x i j = 1 := (w j).ordered.injective
    ((rank_exact w _ j).trans (e.trans (w j).ends.2.symm))
  linarith [I.high]

end Group

end FixedPoint.One.Paper
