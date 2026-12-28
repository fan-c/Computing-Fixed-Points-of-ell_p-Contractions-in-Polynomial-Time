import FixedPoint.OpKeys

noncomputable section
open Finset
namespace FixedPoint.Tariff

open One One.Paper
variable {b : Size} {R : Ports} {k : ℕ} {p : Axis}

/-- A signed axis is stored by the physical knots and the CDF at them.
Indices past the right endpoint alias its last entry. -/
structure AxisData (b : Size) (R : Ports) (p : Axis) where
  short : p.mesh.n ≤ b.H
  atEdge : ∀ i, p.mesh.edge i ∈ₚ R
  atRank : ∀ i, p.F (p.mesh.edge i) ∈ₚ R

namespace AxisData
open Can
variable (a : AxisData b R p)
include a

def edge (i : ℕ) : Can b R 0 (p.mesh.edge i) := read (a.atEdge i)
def rank (i : ℕ) : Can b R 2 (p.rank (p.mesh.edge i)) :=
  ((a.edge i).add (read (a.atRank i))).div two

def inverse {x : ℝ} (h : Can b R 4 x) (hx : x ∈ Set.Icc (0:ℝ) 1) :
    Can b R 11 (p.inverse x hx).val := by
  apply (h.eq one).choose (l:=10)
  · intro e;unfold Axis.inverse;rw [dif_pos e];exact one.up (by decide)
  intro e
  unfold Axis.inverse
  rw [dif_neg e]
  let f := fun i : Fin p.mesh.n =>
    let u := p.mesh.edge i.val
    let v := p.mesh.edge (i.val+1)
    u+(v-u)*((x-p.rank u)/(p.rank v-p.rank u))
  let q := fun i : Fin p.mesh.n => p.rank (p.mesh.edge i.val) ≤ x ∧ x < p.rank (p.mesh.edge (i.val+1))
  have ex : ∃ i, q i := by
    obtain ⟨i,hi,z,t⟩ := first_crossing (n := p.mesh.n) (fun i => p.rank (p.mesh.edge i) ≤ x)
      (by dsimp only;rw [p.mesh.first_edge,p.ends.1];exact hx.1)
      (by dsimp only;rw [p.mesh.last_edge,p.ends.2];exact (lt_of_le_of_ne hx.2 e).not_ge)
    exact ⟨⟨i,hi⟩,z,lt_of_not_ge t⟩
  exact first (b:=b) (R:=R) (k:=6) (l:=8) ex (by simpa using a.short)
    (fun i => ((a.rank i.val).le h).conj (h.lt (a.rank (i.val+1)))) (fun i => f i.val)
    (fun ⟨i,_⟩ => (a.edge i.val).add (((a.edge (i.val+1)).sub (a.edge i.val)).mul
      ((h.sub (a.rank _)).div ((a.rank _).sub (a.rank _)))))

def atPoint {x : ℝ} (h : Can b R k x) (hx : x ∈ Set.Icc (0:ℝ) 1) :
    Can b R (k+12) (p.F x) := by
  have t := h.eq one
  refine (t.choose (l:=k+10) ?_ ?_).up (by omega)
  · intro e;rw [e,p.one];exact one.up (Nat.zero_le _)
  intro e
  let q := fun i : Fin p.mesh.n => p.mesh.edge i.val ≤ x ∧ x < p.mesh.edge (i.val+1)
  have ex : ∃ i, q i := by
    obtain ⟨i,hi,z,t⟩ := first_crossing (n := p.mesh.n) (fun i => p.mesh.edge i ≤ x)
      (by dsimp only;rw [p.mesh.first_edge];exact hx.1)
      (by dsimp only;rw [p.mesh.last_edge];exact (lt_of_le_of_ne hx.2 e).not_ge)
    exact ⟨⟨i,hi⟩,z,lt_of_not_ge t⟩
  let f := fun i : Fin p.mesh.n =>
    let u := p.mesh.edge i.val
    let v := p.mesh.edge (i.val+1)
    2*(p.rank u+(p.rank v-p.rank u)*((x-u)/(v-u)))-x
  let j := Scan.first q ex
  have id : f j.val = p.F x := by
    let u := p.mesh.edge j.val.val
    let v := p.mesh.edge (j.val.val+1)
    have l : u ≤ x := j.property.1
    have r : x < v := j.property.2
    have g : 0 < v-u := sub_pos.mpr (l.trans_lt r)
    obtain ⟨c,z⟩ := p.segment j.val.isLt
    have w : p.rank v-p.rank u = c*(v-u) := z v (l.trans r.le) le_rfl
    have y : p.rank x-p.rank u = c*(x-u) := z x l r.le
    change 2*(p.rank u+(p.rank v-p.rank u)*((x-u)/(v-u)))-x = _
    rw [w,mul_assoc,mul_div_cancel₀ _ g.ne',← y,add_sub_cancel,Axis.rank]
    ring
  rw [← id]
  apply Can.up (k:=max (k+2) (k+8)+2) _ (by omega)
  apply first (k:=k+2) (l:=k+8) ex (by simpa using a.short) _ (fun i => f i.val)
  · rintro ⟨i,_⟩
    let u := i.val
    let v := i.val+1
    exact ((two.mul ((a.rank u).add (((a.rank v).sub (a.rank u)).mul
      ((h.sub (a.edge u)).div ((a.edge v).sub (a.edge u)))))).sub h).up (by omega)
  · intro i
    exact (((a.edge i.val).le h).conj (h.lt (a.edge (i.val+1)))).up (by omega)

end AxisData
end FixedPoint.Tariff
