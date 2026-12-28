import Machine.FnLedger

noncomputable section
namespace FixedPoint.Online.Proof.Rational
open Bits Cells Selection RatGame
variable {S : Type} {p : Env S} {a v u : Point S} {m n i j k w : ℕ}
  {b : Tariff.Size} {D : Band b} {x y r₀ : ℝ}

open Design
variable [NeZero p.x.d] {P : Problem (Fin p.x.d)} {level : ℕ}
  {z : Bank (Design.scale (rounded P p.x.snap)) (n+1)}

open Games Dialog
variable {ms : List (boxGame p P level z).M}
  {q : View.Key (scale (rounded P p.x.snap)) → ℝ}
  {χ : Interior (scale (rounded P p.x.snap)) → Bool}

open Check Finset
variable {c₀ : (boxGame p P level z).Cert} {l : Hyp (Fin p.x.d)}

variable {r₀' : List ℚ} {i₀ : View.Coord (scale (rounded P p.x.snap))}

open Slices
variable {d : Fin p.x.d} {e : (scale (rounded P p.x.snap)).Edge}
  {t : z.view.Ticket (scale (rounded P p.x.snap))}

variable {i : Fin ms.length} {s : Bool}

def chosenKey := Finite.key (r "a") (r "j")
def testRow := Finite.covers (r "sample") (Finite.fine (r "j") (r "k"))
  (Finite.fine (r "j") (r "k"+1))
def sideTag := Finite.tag (r "j") (r "k"+r "side")
def testSpan := Finite.covers (r "sample") (Finite.mark (r "j") (r "c"))
  (Finite.upper (r "j") (r "c"))
def extra := Finite.posterior (r "a") * mag (Finite.coef (r "a") (r "j") (r "side")) *
  Finite.penalty (r "j") (r "c")
def paySide := block [set "c" sideTag,onlyIf testSpan (inc "resid" extra)]
def payRow := block [set "k" chosenKey,onlyIf testRow (set "incidence" 1),times "side" 2 paySide]
def activeRow := lt 0 (Finite.posterior (r "a"))
def checkRow := onlyIf activeRow payRow

variable (g : Ledger p P level z ms r₀' c₀ l a) (pt : Site (p:=p) a v d x)
include g pt

theorem positiveRow (ix : num v "a" = i.val) :
    val v.mem activeRow = 1 ↔ 0 < post ms r₀' l i := by
  rw [activeRow,testLt]
  change ((0:ℚ):ℝ) < (cell v "1/posterior" ⌊num v "a"⌋₊ 0:ℝ) ↔ _
  rw [ix,Nat.floor_natCast,g.weight pt.same,Rat.cast_zero]

theorem chosenRead (ix : num v "a" = i.val) :
    val v.mem chosenKey = ((ms.get i).index d).val := by
  change cell v "2/key" ⌊num v "a"⌋₊ ⌊num v "j"⌋₊ = _
  rw [ix,pt.axis,Nat.floor_natCast,Nat.floor_natCast,(g.readRow pt.same i).key]

theorem rowTest (k : num v "k" = ((ms.get i).index d).val) :
    val v.mem testRow = 1 ↔ rowHit ms d x i := by
  rw [testRow,Finite.covers,testAnd,testLe,testLe]
  let j := (ms.get i).index d
  have f := (g.readTable pt.same d).fine
  change (cell v "2/fine" ⌊num v "j"⌋₊ ⌊num v "k"⌋₊:ℝ) ≤ (num v "sample":ℝ) ∧
    (num v "sample":ℝ) ≤ (cell v "2/fine" ⌊num v "j"⌋₊ ⌊num v "k"+1⌋₊:ℝ) ↔ _
  rw [k,pt.axis,pt.sample,Nat.floor_natCast,Nat.floor_natCast,← Nat.cast_succ,Nat.floor_natCast]
  have h₁ : (cell v "2/fine" d.val j.val:ℝ) = _ := f j.castSucc
  have h₂ : (cell v "2/fine" d.val (j.val+1):ℝ) = _ := f j.succ
  change (cell v "2/fine" d.val j.val:ℝ) ≤ x ∧ x ≤ (cell v "2/fine" d.val (j.val+1):ℝ) ↔ _
  rw [h₁,h₂];rfl

theorem sideTagEq (k : num v "k" = ((ms.get i).index d).val) (side : num v "side" = sidePos s) :
    let m := scale (rounded P p.x.snap)
    val v.mem sideTag = m.markNumber (z.view.tag m d (sideEdge ms d i s)) := by
  intro m
  change cell v "2/tag" ⌊num v "j"⌋₊ ⌊num v "k"+num v "side"⌋₊ = _
  rw [k,pt.axis,side,Nat.floor_natCast,← Nat.cast_add,Nat.floor_natCast,← adjVal]
  exact (g.readTable pt.same d).tags _

end FixedPoint.Online.Proof.Rational
