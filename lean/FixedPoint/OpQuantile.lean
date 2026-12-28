import FixedPoint.OpFinite

noncomputable section
open Finset
namespace FixedPoint.Tariff.Finite

open RatGame Can
variable {J : Type} {j : J} {d : State J} {p : Profile} {b : Size} {R U : Ports}

/-- The coordinates and open-span heights suffice for the exact continuous
law. Knot values themselves have zero mass and are never read by a CDF. -/
structure Stored (b : Size) (R : Ports) (p : Profile) where
  size : p.n ≤ b.H
  marks : ∀ y ∈ p.marks, y ∈ₚ R
  edges : ∀ i, p.edge i ∈ₚ R
  weights : ∀ i, i < p.n → p.weight i ∈ₚ R

namespace Stored
variable (a : Stored b R p)
include a

def mono (t : R ⊑ₚ U) : Stored b U p :=
  ⟨a.size,fun y h => t (a.marks y h),fun i => t (a.edges i),fun i h => t (a.weights i h)⟩

def area {x : ℝ} {k : ℕ} (e : Can b R k x) :
    Can b R (k+5) (p.primitive x) := by
  apply Can.sum (k:=k+3) (by rw [card_range];exact a.size)
  intro i h
  exact ((read (a.weights i (mem_range.mp h))).mul
    ((read (a.edges i)).maximum (e.minimum (read (a.edges (i+1)))))).up (by omega)

def cdf {x : ℝ} {k : ℕ} (e : Can b R k x) : Can b R (k+8) (p.read x) := by
  rw [Profile.read_eq]
  exact (((a.area (e.minimum one)).sub (a.area (e.minimum zero))).div
    ((a.area one).sub (a.area zero))).up (by omega)

def pick (g : p.Models d j) {x : ℝ} (u : Can b R 3 x) (l : 0 ≤ x) (h : x < 1) :
    Can b R 14 (g.pick x l h).val := by
  let q := fun i : Fin p.n => p.read (p.edge i.val) ≤ x ∧ x < p.read (p.edge (i.val+1))
  have ex : ∃ i, q i := by
    obtain ⟨m,n⟩ := Profile.ends_cdf d j
    obtain ⟨i,hi,y,z⟩ := first_crossing (n:=p.n) (fun i => p.read (p.edge i) ≤ x)
      (by dsimp only;rw [p.first_edge,g.correct,m];exact l)
      (by dsimp only;rw [p.last_edge,g.correct,n];exact h.not_ge)
    exact ⟨⟨i,hi⟩,y,lt_of_not_ge z⟩
  let f := fun i : Fin p.n =>
    let y := p.edge i.val
    let z := p.edge (i.val+1)
    y+(z-y)*((x-p.read y)/(p.read z-p.read y))
  have v i := a.cdf (read (a.edges i))
  exact first (k:=10) (l:=12) ex (by simpa using a.size)
    (fun i => ((v i.val).le u).conj (u.lt (v (i.val+1)))) (fun i => f i.val)
    (fun ⟨i,_⟩ => (read (a.edges i.val)).add (((read (a.edges (i.val+1))).sub
      (read (a.edges i.val))).mul ((u.sub (v _)).div ((v _).sub (v _)))))

def median (g : p.Models d j) : Can b R 14 g.median.val :=
  a.pick g (half.up (by decide)) (by norm_num) (by norm_num)

def quantile (g : p.Models d j) {x : ℝ} (u : Can b R 3 x) (l : 0 ≤ x) (h : x ≤ 1) :
    Can b R 16 (g.quantile x l h).val := by
  apply (u.eq zero).choose (l:=15)
  · intro t;unfold Profile.Models.quantile;rw [dif_pos t];exact zero.up (by decide)
  intro t
  unfold Profile.Models.quantile
  rw [dif_neg t]
  apply (u.eq one).choose (l:=14)
  · intro w;rw [dif_pos w];exact one.up (by decide)
  intro w
  rw [dif_neg w]
  exact a.pick g u _ _

end Stored
end FixedPoint.Tariff.Finite
