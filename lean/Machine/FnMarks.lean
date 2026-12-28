import Machine.FnOffsets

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

def medianMark := Finite.rawMark (r "R") (Finite.med (r "j"))
def tailMarks := [medianMark,times "k" (r "layers") inserts]

structure Marks (X : Data J) (m : u₀.Models st d) (a : Point S) (j i : ℕ) (v : Point S) : Prop where
  same : Same a v offsetsKeys
  keep : ∀ l k, l ≠ j ∨ k < Design.R X → cell v "2/mark" l k = cell a "2/mark" l k
  center : (cell v "2/mark" j (Design.R X):ℝ) = cleanMark (Scale.median m)
  left : ∀ k, k < i → (cell v "2/mark" j (Design.R X+1+2*k):ℝ) =
    cleanMark (Scale.median m-offset X k)
  right : ∀ k, k < i → (cell v "2/mark" j (Design.R X+2+2*k):ℝ) =
    cleanMark (Scale.median m+offset X k)

theorem tailRun (h : Budget p X B) (g : Measured X u₀ (B.W 0)) (m : u₀.Models st d)
    (rdy : Current p X u₀ j a) (med : (cell a "1/med" j 0:ℝ) = Scale.median m) :
    ∃ v, Front p tailMarks a v ∧ Marks X m a j (layers X) v := by
  have value : (val a.mem (Finite.med (r "j")):ℝ) = Scale.median m := by
    change (cell a "1/med" ⌊num a "j"⌋₊ 0:ℝ) = _
    rw [rdy.index,Nat.floor_natCast,med]
  obtain ⟨u,run,f⟩ := rawWrite (p:=p) (idx:=r "R") (e:=Finite.med (r "j"))
    rdy.index rdy.c.scale value (medianWidth g m) (h.cap (by decide))
  have init : Marks X m a j 0 u :=
    ⟨f.frame.more (by decide),fun l k h => f.keep _ _ (h.imp_right LT.lt.ne),
      f.value,by simp,by simp⟩
  have count : ⌊val u.mem (r "layers")⌋₊ = layers X := by
    rw [reg,f.frame.num _ (by decide),rdy.c.layers,Nat.floor_natCast]
  have oneStep (i) (hi : i < layers X) (v : Point S) (z : Marks X m a j i v) :
      ∃ y, Runs p inserts (v.set "k" i) y ∧ Marks X m a j (i+1) y := by
    have now := rdy.carry z.same (by decide)
    obtain ⟨y,s,q⟩ := pairRun h g m now (by rw [z.same.cell _ (by decide),med]) hi
    refine ⟨y,s,z.same.trans q.same,?_,?_,?_,?_⟩
    · intro l k cond
      rw [q.keep _ _ (cond.imp_right (by intro e;omega)),z.keep _ _ cond]
    · rw [q.keep _ _ (Or.inr (by omega)),z.center]
    · intro k hk
      rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hl|hl
      · rw [q.keep _ _ (Or.inr (by omega)),z.left k hl]
      · subst k;exact q.left
    · intro k hk
      rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hl|hl
      · rw [q.keep _ _ (Or.inr (by omega)),z.right k hl]
      · subst k
        rw [show Design.R X+2+2*i=Design.R X+1+2*i+1 by omega]
        exact q.right
  obtain ⟨v,go,data⟩ := iterate (p:=p) (s:="k") (R:=Marks X m a j) count
    ((layerLimit X).trans h.fuel) init oneStep
  exact ⟨v,.cons run (.cons go .nil),data⟩

theorem markData (m : u₀.Models st d) (f : Coarse X m a j (Design.R X) u)
    (g : Marks X m u j (layers X) v) (k : (Design.scale X).Mark) :
    (cell v "2/mark" j ((Design.scale X).markNumber k):ℝ) = (Design.scale X).mark m k := by
  rcases k with i|(_|⟨_|_,k⟩)
  · have lt : i.val < Design.R X := by rw [← coarseCount];exact i.isLt
    rw [Scale.markNumber,g.keep _ _ (Or.inr lt)]
    exact f.values i lt
  · conv_lhs => rw [Scale.markNumber,coarseCount]
    exact g.center
  · conv_lhs => rw [Scale.markNumber,coarseCount]
    exact g.left k.val k.isLt
  · conv_lhs => rw [Scale.markNumber,coarseCount]
    exact g.right k.val k.isLt

end FixedPoint.Online.Proof.Rational
