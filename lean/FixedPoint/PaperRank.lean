import FixedPoint.PaperAxis

noncomputable section
open Finset Real
namespace FixedPoint.One.Paper

namespace Axis
variable (p : Axis)

def mesh : Profile := ⟨p.marks,fun _ => 0,fun _ _ _ => rfl⟩
def rank (x : ℝ) := (x+p.F x)/2

theorem ends : p.rank 0 = 0 ∧ p.rank 1 = 1 := by
  norm_num [rank,p.zero,p.one]

theorem ordered : StrictMono p.rank := by
  intro u v h
  unfold rank
  linarith [p.mono h.le]

theorem segment {k : ℕ} (h : k < p.mesh.n) :
    ∃ c : ℝ, ∀ x, p.mesh.edge k ≤ x → x ≤ p.mesh.edge (k+1) →
    p.rank x - p.rank (p.mesh.edge k) = c * (x-p.mesh.edge k) := by
  obtain ⟨ha,hb,hc⟩ := p.mesh.interval h
  have gap (z : ℝ) (hz : z ∈ p.marks) : z ≤ p.mesh.edge k ∨ p.mesh.edge (k+1) ≤ z := by
    by_contra! bad
    obtain ⟨i,hi⟩ := p.mesh.index (x := z) (by
      exact mem_insert_of_mem (mem_insert_of_mem (mem_filter.mpr
        ⟨hz,ha.trans bad.1.le,bad.2.le.trans hc⟩)))
    rw [Profile.edge,dif_pos (h.trans p.mesh.last),Profile.edge,dif_pos (lt_of_le_of_lt h p.mesh.last),← hi] at bad
    have h₁ : k < i.val := p.mesh.ordered.lt_iff_lt.mp bad.1
    have h₂ : i.val < k+1 := p.mesh.ordered.lt_iff_lt.mp bad.2
    omega
  obtain ⟨m,hm⟩ := p.affine _ _ hb.le gap
  exact ⟨(1+m)/2,fun x l u => by unfold rank;linarith [hm x l u]⟩

/-- Exact inverse by a scan of consecutive ranked knots and interpolation. -/
def inverse (s : ℝ) (hs : s ∈ Set.Icc (0:ℝ) 1) :
    {x : ℝ // x ∈ Set.Icc (0:ℝ) 1 ∧ p.rank x = s} := by
  by_cases e : s = 1
  · exact ⟨1,⟨zero_le_one,le_rfl⟩,p.ends.2.trans e.symm⟩
  have r := lt_of_le_of_ne hs.2 e
  let P := fun k : Fin p.mesh.n =>
    p.rank (p.mesh.edge k.val) ≤ s ∧ s < p.rank (p.mesh.edge (k.val+1))
  have ex : ∃ k, P k := by
    obtain ⟨k,hk,l,r⟩ := first_crossing (n := p.mesh.n)
      (fun i => p.rank (p.mesh.edge i) ≤ s)
      (by dsimp only;rw [p.mesh.first_edge,p.ends.1];exact hs.1)
      (by dsimp only;rw [p.mesh.last_edge,p.ends.2];exact r.not_ge)
    exact ⟨⟨k,hk⟩,l,lt_of_not_ge r⟩
  let z := Scan.first P ex
  let k := z.val.val
  let u := p.mesh.edge k
  let v := p.mesh.edge (k+1)
  have hl : p.rank u ≤ s := z.property.1
  have hr : s < p.rank v := z.property.2
  have d : 0 < p.rank v - p.rank u := by linarith
  let t := (s-p.rank u)/(p.rank v-p.rank u)
  have tl : 0 ≤ t := div_nonneg (by linarith) d.le
  have tr : t ≤ 1 := (div_le_one d).mpr (by linarith)
  have e : 0 ≤ u ∧ u < v ∧ v ≤ 1 := p.mesh.interval z.val.isLt
  let x := u+(v-u)*t
  have xl : u ≤ x := le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr e.2.1.le) tl)
  have xr : x ≤ v := by unfold x;nlinarith [e.2.1]
  refine ⟨x,⟨e.1.trans xl,xr.trans e.2.2⟩,?_⟩
  obtain ⟨c,form⟩ := p.segment z.val.isLt
  have fx : p.rank x - p.rank u = c*(x-u) := form x xl xr
  have fv : p.rank v - p.rank u = c*(v-u) := form v e.2.1.le le_rfl
  have tx : x-u = (v-u)*t := by unfold x;ring
  rw [tx,← mul_assoc,← fv,show (p.rank v-p.rank u)*t = s-p.rank u from
    mul_div_cancel₀ _ d.ne'] at fx
  linarith


theorem exact_metric (x y : ℝ) :
    2*|p.rank x-p.rank y| = |x-y| + |p.F x-p.F y| := by
  rcases le_total x y with l|l
  · rw [abs_of_nonpos (sub_nonpos.mpr (p.ordered.monotone l)),
      abs_of_nonpos (sub_nonpos.mpr l),abs_of_nonpos (sub_nonpos.mpr (p.mono l))]
    unfold rank
    ring
  · rw [abs_of_nonneg (sub_nonneg.mpr (p.ordered.monotone l)),
      abs_of_nonneg (sub_nonneg.mpr l),abs_of_nonneg (sub_nonneg.mpr (p.mono l))]
    unfold rank
    ring

end Axis

end FixedPoint.One.Paper
