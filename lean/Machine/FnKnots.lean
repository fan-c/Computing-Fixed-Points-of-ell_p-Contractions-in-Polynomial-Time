import Machine.FnMarks

noncomputable section
namespace FixedPoint.Online.Proof.Rational
open Bits Cells Selection RatGame
variable {S : Type} {p : Env S} {a v u : Point S} {m n i j k w : ℕ}
  {b : Tariff.Size} {D : Band b} {x y r₀ : ℝ}

open Design
variable {J : Type} [Fintype J] [Nonempty J] {X : Data J} {B : Band (Tariff.Finite.capacity X)}
local instance (s : String) : Decidable (Init.legalName s) := by unfold Init.legalName;infer_instance
local instance (d s : String) : Decidable (Init.other d s) := by unfold Init.other;infer_instance

open Slices
variable {u₀ : Profile} {st : FixedPoint.State J} {d : J}

def knotKeys := ["k","e","1/med","2/fine","2/mark"] ++ Slices.scratch

structure Knots (X : Data J) (m : u₀.Models st d) (a : Point S) (j : ℕ) (v : Point S) : Prop where
  same : Same a v knotKeys
  medOthers : ∀ l, l ≠ j → cell v "1/med" l 0 = cell a "1/med" l 0
  fineOthers : ∀ l k, l ≠ j → cell v "2/fine" l k = cell a "2/fine" l k
  markOthers : ∀ l k, l ≠ j → cell v "2/mark" l k = cell a "2/mark" l k
  median : (cell v "1/med" j 0:ℝ) = Scale.median m
  labels : LabelsReady (Design.scale X) m j v

set_option maxHeartbeats 1800000 in
theorem axisKnots (h : Budget p X B) (g : Measured X u₀ (B.W 0)) (m : u₀.Models st d)
    (rdy : Current p X u₀ j a) :
    ∃ v, Runs p Finite.axisKnots a v ∧ Knots X m a j v := by
  obtain ⟨u,med,fr,others,value⟩ := medianRun h g m rdy
  have ru := rdy.carry fr (by decide)
  obtain ⟨v,fin,f⟩ := fineRun h g m ru
  have rv := ru.carry f.same (by decide)
  obtain ⟨y,coarse,c⟩ := coarseRun h g m rv
  have ry := rv.carry c.same (by decide)
  have center : (cell y "1/med" j 0:ℝ) = Scale.median m := by
    rw [c.same.cell _ (by decide),f.same.cell _ (by decide),value]
  obtain ⟨z,tail,w⟩ := tailRun h g m ry center
  have rz := ry.carry w.same (by decide)
  have frame : Same a z knotKeys :=
    (((fr.more (ys:=knotKeys) (by decide)).trans (f.same.more (by decide))).trans
      (c.same.more (by decide))).trans (w.same.more (by decide))
  refine ⟨z,(med.append (.cons fin (.cons coarse tail))).blockRun,frame,?_,?_,?_,?_,
    rz.index,rz.c.countN,rz.c.marks,markData m c w,?_⟩
  · intro l ne
    rw [w.same.cell _ (by decide),c.same.cell _ (by decide),f.same.cell _ (by decide),others l ne]
  · intro l k ne
    rw [w.same.cell _ (by decide),c.same.cell _ (by decide),f.other _ _ ne,fr.cell _ (by decide)]
  · intro l k ne
    rw [w.keep _ _ (Or.inl ne),c.other _ _ ne,f.same.cell _ (by decide),fr.cell _ (by decide)]
  · rw [w.same.cell _ (by decide),center]
  · intro i
    rw [w.same.cell _ (by decide),c.same.cell _ (by decide)]
    exact f.values i i.isLt

end FixedPoint.Online.Proof.Rational
