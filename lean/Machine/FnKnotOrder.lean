import Machine.FnInsert

noncomputable section
namespace FixedPoint.Online.Proof.Rational
open Bits Cells Selection RatGame
variable {S : Type} {p : Env S} {a v u : Point S} {m n i j k w : ℕ}
  {b : Tariff.Size} {D : Band b} {x y r₀ : ℝ}


open Slices
variable {c : Curve m} {names : List String}

open Finset
variable {U V : Profile} {J : Type} [Fintype J] {X : Data J}

theorem Refines.finish [Nonempty J] (f : Refines U V c w) (g : Measured X V w)
    (all : ∀ x ∈ V.keys, c.knot x) :
    m = V.n ∧ ∀ i, i ≤ m → c.e i = V.edge i := by
  have eq (i : ℕ) (hi : i ≤ m) : c.e i = V.edge i := by
    induction i with
    | zero => rw [c.first,V.first_edge]
    | succ i ih =>
      have e := ih (Nat.le_of_succ_le hi)
      have hi' : i < V.n := hi.trans f.bound
      have le₁ := (all _ (keyEdge V hi')).noCross hi
      have le₂ := (show g.curve.knot (c.e (i+1)) from keyAt (f.every _ hi)).noCross hi'
      exact le_antisymm (le₁.resolve_left
        (not_le.mpr (e.trans_lt (V.interval hi').2.1))) (le₂.resolve_left
        (not_le.mpr (e.symm.trans_lt (c.step i hi))))
  refine ⟨f.bound.antisymm (le_of_not_gt ?_),eq⟩
  intro lt
  have h := V.interval lt
  rw [← eq m le_rfl,c.last] at h
  exact h.2.1.not_ge h.2.2

def mid (V : Profile) (i : ℕ) := (V.edge i + V.edge (i+1))/2

theorem midBetween (h : i < V.n) : V.edge i < mid V i ∧ mid V i < V.edge (i+1) := by
  unfold mid
  constructor <;> linarith [(V.interval h).2.1]

structure SplitReads (a : Point S) (j : ℕ) (U V : Profile) : Prop where
  count : cell a "1/m" j 0 = V.n
  edge : ∀ i, i ≤ V.n → (cell a "2/edge" j i:ℝ) = V.edge i
  height : ∀ i, i < V.n → (cell a "2/u" j i:ℝ) = U.f (mid V i)

theorem Refines.complete [Nonempty J] (f : Refines U V c w) (g : Measured X V w)
    (all : ∀ x ∈ V.keys, c.knot x) (r : Slices.Reads a j c) :
    SplitReads a j U V := by
  obtain ⟨e,h⟩ := f.finish g all
  subst m
  refine ⟨r.len,fun i hi => (r.edge i hi).trans (h i hi),?_⟩
  intro i hi
  rw [r.ht _ hi]
  exact f.values _ hi _ (by rw [h i hi.le];exact (midBetween hi).1)
    (by rw [h _ hi];exact (midBetween hi).2)

end FixedPoint.Online.Proof.Rational
