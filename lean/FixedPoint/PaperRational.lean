import FixedPoint.PaperEvaluation

noncomputable section
open Finset Real
namespace FixedPoint.One.Paper

abbrev Q := (algebraMap ℚ ℝ).fieldRange
theorem qnum (n : ℕ) [n.AtLeastTwo] : (OfNat.ofNat n : ℝ) ∈ Q := by
  simp

macro "rational_data" : tactic =>
  `(tactic| repeat' (first | assumption | apply Q.add_mem | apply Q.sub_mem | apply Q.mul_mem | apply Q.inv_mem | apply Q.div_mem | apply Q.neg_mem | apply Q.zpow_mem | apply Q.pow_mem | apply Q.zero_mem | apply Q.one_mem | apply Q.natCast_mem | apply Q.intCast_mem | apply qnum))
theorem rational_clip {x : ℝ} (h : x ∈ Q) : unit x ∈ Q := by
  simp only [unit,max_def,min_def];split_ifs <;> rational_data

structure Axis.Rational (p : Axis) : Prop where
  marks : ∀ x ∈ p.marks, x ∈ Q
  cdf : ∀ x : ℝ, x ∈ Q → p.F x ∈ Q

namespace Axis.Rational
variable {p : Axis} (h : p.Rational)
include h

theorem knot (k : ℕ) : p.mesh.edge k ∈ Q := by
  unfold Profile.edge
  split
  · rename_i e
    let i : Fin p.mesh.keys.card := ⟨k,e⟩
    have t : p.mesh.node i ∈ p.mesh.keys := (p.mesh.keys.orderIsoOfFin rfl i).property
    simp only [Profile.keys,mem_insert,mem_filter] at t
    change p.mesh.node i ∈ Q
    rcases t with t|t|t
    · rw [t];exact Q.zero_mem
    · rw [t];exact Q.one_mem
    · exact h.marks _ t.1
  · exact Q.one_mem

theorem rank {x : ℝ} (hx : x ∈ Q) : p.rank x ∈ Q := by
  unfold Axis.rank
  have := h.cdf x hx
  rational_data

theorem inverse {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) (r : s ∈ Q) :
    (p.inverse s hs).val ∈ Q := by
  unfold Axis.inverse
  split
  · exact Q.one_mem
  · dsimp only
    apply Q.add_mem (h.knot _)
    apply Q.mul_mem (Q.sub_mem (h.knot _) (h.knot _))
    exact Q.div_mem (Q.sub_mem r (h.rank (h.knot _)))
      (Q.sub_mem (h.rank (h.knot _)) (h.rank (h.knot _)))

theorem update {I : Interval} (l : I.l ∈ Q) (r : I.r ∈ Q) : (p.update I).Rational where
  marks x hx := by
    change x ∈ insert I.l (insert I.r p.marks) at hx
    simp only [Finset.mem_insert] at hx
    rcases hx with e|e|g
    · exact e.symm ▸ l
    · exact e.symm ▸ r
    · exact h.marks x g
  cdf x hx := by
    have a := h.cdf _ l
    have b := h.cdf _ r
    have c := h.cdf _ hx
    simp only [Axis.update,Axis.extra,Axis.mass]
    split_ifs <;> rational_data
end Axis.Rational

variable {J : Type} [Fintype J] [Nonempty J] {P : Input J} {w : J → Axis}

def RationalFeed (Y : Feed P) := ∀ x, InCube x → (∀ j, x j ∈ Q) → ∀ j, Y.Y x j ∈ Q

omit [Nonempty J] in
theorem rational_gamma (e : P.ε ∈ Q) : γ P ∈ Q := by unfold γ;rational_data

theorem rational_device (e : P.ε ∈ Q) (u : Bool) : RationalFeed (device P u).feed := by
  intro x hx _ j
  apply Q.mul_mem (Q.sub_mem Q.one_mem (rational_gamma e))
  generalize h : P.F (if u then snap (plan P).bits x else x) = y
  have a : InCube y := by rw [← h];apply P.cube;split;exact snap_cube hx _;exact hx
  obtain ⟨k,eq⟩ := (Grid.spec (plan P).bits (a j)).2.2
  change Grid.round (plan P).bits (P.F (if u then snap (plan P).bits x else x) j) ∈ Q
  rw [h,eq]
  rational_data

theorem rational_h (P : Input J) : (plan P).h ∈ Q := by
  change (1/8:ℝ)^2 / (256*(Fintype.card J:ℝ)^2*((plan P).Λ:ℝ)^2) ∈ Q
  rational_data

theorem rational_z {z : J → ℝ} (hz : (plan P).lattice z) (j : J) : z j ∈ Q := by
  obtain ⟨i,hi⟩ := hz j
  rw [hi]
  have := rational_h P
  rational_data

theorem rational_x (hw : ∀ j, (w j).Rational) {z : J → ℝ}
    (hz : (plan P).lattice z) (j : J) : physical w z j ∈ Q :=
  (hw j).inverse (clipped z j) (rational_clip (rational_z hz j))

end FixedPoint.One.Paper
