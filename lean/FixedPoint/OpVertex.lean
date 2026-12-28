import FixedPoint.OpPartition

noncomputable section
open Finset
namespace FixedPoint.Tariff.Finite

open RatGame RatGame.View Can
variable {J : Type} [Fintype J] [Nonempty J] {P : Data J} {s : Scale (P.p-1) P.z}
  {b : Size} {R U : Ports}

open Draft (Shape Span)
omit [Nonempty J]

structure Local (b : Size) (R : Ports) (s : Scale (P.p-1) P.z) (C : Span) where
  f : Fits b s
  params : Header s R
  left : Can b R 27 C.a
  right : Can b R 27 C.b

namespace Local
variable {C : Span} (a : Local b R s C)
include a

def cells : Can b R 30 (s.shape.cells C:ℝ) := by
  have n : s.shape.cells C ≤ 2^b.H :=
    (s.shape.cell_count C).2.trans (Nat.pow_le_pow_right (by decide) (Nat.le_of_succ_le a.f.search))
  exact ((a.right.sub a.left).div (read a.params.mesh)).ceil n

def node (i : ℕ) : Can b R 33 (s.shape.nodeI C i) := by
  have e := a.cells
  have m : min i s.shape.N ≤ 2^b.H :=
    (min_le_right _ _).trans (Nat.pow_le_pow_right (by decide) (Nat.le_of_succ_le a.f.search))
  have v : Can b R 31 (↑(min i (s.shape.cells C)):ℝ) := by
    have w := (index _ m).minimum e
    rw [← Nat.cast_min,min_assoc,min_eq_right (s.shape.cell_count C).2] at w
    exact w
  exact a.left.add (v.mul ((a.right.sub a.left).div e))

def rad {i : ℕ} (h : i ≤ b.H) : Can b R 30 (Shape.rad C (P.p-1) i) := by
  have z := (one (b:=b) (R:=R)).add (one.div
    ((numeral 4 (by decide)).mul (((read a.params.p).sub one).add one)))
  exact ((a.right.sub a.left).div two).div (z.power h)

def tags (i : s.shape.Tag) :
    Can b R 31 (s.shape.a C i) × Can b R 31 (s.shape.b C i) := by
  have inner : Can b R 30 (s.shape.inn C i.2) := by
    unfold Shape.inn;split
    · exact zero.up (by decide)
    · exact a.rad (i.2.isLt.le.trans a.f.tags)
  have outer : Can b R 30 (s.shape.out C i.2) := by
    unfold Shape.out;split
    · exact a.rad (Nat.le_of_succ_le a.f.tags)
    · exact a.rad ((Nat.sub_le _ _).trans (i.2.isLt.le.trans a.f.tags))
  unfold Shape.a Shape.b;split
  · exact ⟨a.right.sub outer,a.right.sub inner⟩
  · exact ⟨a.left.add inner,a.left.add outer⟩

def entry (i : ℕ) (j : s.shape.Key) : Can b R 39 (s.shape.φ₀I C i j) := by
  let x := s.shape.nodeI C i
  let p := fun t => s.shape.a C t ≤ x ∧ x ≤ s.shape.b C t
  let f := fun k => if j.1 = k then s.shape.massAt (s.shape.θ C k x) j.2 else 0
  have v := s.shape.locate C x (s.shape.node_memI C i)
  have ex : ∃ k ∈ s.shape.bands, p k := ⟨v.val,s.shape.bands_mem _,v.property⟩
  have count : Fintype.card s.shape.Tag ≤ b.H := by
    apply le_trans _ a.f.basis
    rw [Fintype.card_prod (α:=s.shape.Tag)]
    exact Nat.le_mul_of_pos_right _ (Fintype.card_pos (α:=Option (Fin s.shape.n)))
  have e (k) : Can b R 37 (f k) := by
    have t : Can b R 35 (s.shape.θ C k x) :=
      ((a.node i).sub (a.tags k).1).div ((a.tags k).2.sub (a.tags k).1)
    unfold f;split
    · unfold Shape.massAt
      cases j.2 with
      | none => exact (t.raised (read a.params.degree) (Nat.le_of_succ_le a.f.degree)).up (by decide)
      | some z => exact (t.power (z.isLt.le.trans (Nat.le_of_succ_le a.f.degree))).sub (t.power ((Nat.succ_le_of_lt z.isLt).trans (Nat.le_of_succ_le a.f.degree)))
    · exact zero.up (by decide)
  exact firstPhysical (k:=35) _ ex (s.shape.bands_count.le.trans count)
    (fun i' => (((a.tags i').1.le (a.node i)).conj ((a.node i).le (a.tags i').2)))
    (fun k => f k.val) (fun k => e k.val)

end Local
end FixedPoint.Tariff.Finite
