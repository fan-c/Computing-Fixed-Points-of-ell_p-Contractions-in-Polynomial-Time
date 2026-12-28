import Machine.FnCoarse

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

def leftMark := Finite.rawMark (r "R"+1+2*r "k")
  (Finite.med (r "j")-at₁ "gap" (r "k"))
def rightMark := Finite.rawMark (r "R"+2+2*r "k")
  (Finite.med (r "j")+at₁ "gap" (r "k"))
def inserts := block [leftMark,rightMark]
def offsetsKeys := ["k","2/mark"]

structure Pair (a v : Point S) (j i : ℕ) (x y : ℝ) : Prop where
  same : Same a v offsetsKeys
  keep : ∀ l k, l ≠ j ∨ k < i → cell v "2/mark" l k = cell a "2/mark" l k
  left : (cell v "2/mark" j i:ℝ) = cleanMark x
  right : (cell v "2/mark" j (i+1):ℝ) = cleanMark y

theorem pairRun (h : Budget p X B) (g : Measured X u₀ (B.W 0)) (m : u₀.Models st d)
    (rdy : Current p X u₀ j a) (med : (cell a "1/med" j 0:ℝ) = Scale.median m)
    (lt : i < layers X) :
    ∃ v, Runs p inserts (a.set "k" i) v ∧ Pair a v j (Design.R X+1+2*i)
      (Scale.median m-offset X i) (Scale.median m+offset X i) := by
  let z := a.set "k" i
  let idx := Design.R X+1+2*i
  have left : val z.mem (r "R"+1+2*r "k") = idx := by
    change num a "R"+1+2*(i:ℚ) = _
    rw [rdy.c.scale];unfold idx;push_cast;rfl
  have evalL : (val z.mem (Finite.med (r "j")-at₁ "gap" (r "k")):ℝ) =
      Scale.median m-offset X i := by
    change ((cell a "1/med" ⌊num a "j"⌋₊ 0 - cell a "1/gap" ⌊(i:ℚ)⌋₊ 0:ℚ):ℝ) = _
    rw [rdy.index,Nat.floor_natCast,Nat.floor_natCast,Rat.cast_sub,med,rdy.c.offsets i lt]
  have x := (medianWidth g m).up (B.mono (by decide : 0 ≤ 3))
  have y := gapWidth X B (lt.le.trans (layerLimit X))
  obtain ⟨v,lv,w⟩ := rawWrite (a:=z) (p:=p) (idx:=r "R"+1+2*r "k")
    (e:=Finite.med (r "j")-at₁ "gap" (r "k")) rdy.index left evalL
    (shortSub x y) (h.cap (by decide))
  have f : Same a v offsetsKeys :=
    ((Same.refl _).set (s:="k") (by decide) _).trans (w.frame.more (by decide))
  have c := rdy.carry f (by decide)
  have ik : num v "k" = i := (w.frame.num _ (by decide)).trans rfl
  have right : val v.mem (r "R"+2+2*r "k") = ((idx+1:ℕ):ℚ) := by
    change num v "R"+2+2*num v "k" = _
    rw [c.c.scale,ik];unfold idx;push_cast;ring
  have evalR : (val v.mem (Finite.med (r "j")+at₁ "gap" (r "k")):ℝ) =
      Scale.median m+offset X i := by
    change ((cell v "1/med" ⌊num v "j"⌋₊ 0 + cell v "1/gap" ⌊num v "k"⌋₊ 0:ℚ):ℝ) = _
    rw [c.index,ik,Nat.floor_natCast,Nat.floor_natCast,Rat.cast_add,
      f.cell "1/med" (by decide),med,c.c.offsets i lt]
  obtain ⟨u,ru,t⟩ := rawWrite (a:=v) (p:=p) (idx:=r "R"+2+2*r "k")
    (e:=Finite.med (r "j")+at₁ "gap" (r "k")) c.index right evalR
    (shortAdd x y) (h.cap (by decide))
  refine ⟨u,lv.cons (ru.cons .skip),f.trans (t.frame.more (by decide)),?_,?_,t.value⟩
  · intro l k cond
    change l ≠ j ∨ k < idx at cond
    rw [t.keep _ _ (cond.imp_right (fun z => by omega)),
      w.keep _ _ (cond.imp_right (fun z => by omega))]
    simp [z,afterSet]
  · rw [t.keep _ _ (.inr (Nat.ne_of_lt (Nat.lt_succ_self idx)))];exact w.value

end FixedPoint.Online.Proof.Rational
