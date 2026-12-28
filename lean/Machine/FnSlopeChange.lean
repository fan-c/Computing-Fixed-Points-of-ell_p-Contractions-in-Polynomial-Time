import Machine.FnOuterSlopes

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

variable {k₁ : Fin p.x.d → Fin (scale (rounded P p.x.snap)).N} {d : Fin p.x.d}
  {x₁ : Inner.Key (scale (rounded P p.x.snap)).shape → ℝ}

open Check
variable {ts : List (innerBox p P level z k₁).M}

variable {cert : (innerBox p P level z k₁).Cert} {wit : z.view.Witness (scale (rounded P p.x.snap)) k₁}

variable {l h₀ : Hyp (Fin p.x.d)}
  {t : (scale (rounded P p.x.snap)).Mark}
  {u₀ : (scale (rounded P p.x.snap)).shape.Key}

theorem cutNext (c : View.Coord (scale (rounded P p.x.snap)))
    (wit : z.view.Witness (scale (rounded P p.x.snap)) k₁)
    (l : Hyp (Fin p.x.d)) (u : (scale (rounded P p.x.snap)).shape.Key) :
    let X := rounded P p.x.snap
    let idx := addAt (p:=p) X z.view k₁ l u
    let i := keyPos (scale X).shape u
    cutValue wit l (i+1) c =
      if coord X c = coord X idx then tally (slopePart wit c) (hypNum l+1)
      else cutValue wit l i c := by
  intro X idx i
  by_cases e : coord X c = coord X idx
  · rw [if_pos e,coordUnique X e,cutValue,if_pos (show keyPos (scale (rounded P p.x.snap)).shape idx.2.2 < i+1 from Nat.lt_succ_self i),tallyNext]
  rw [if_neg e,cutValue,cutValue]
  by_cases f : keyPos (scale X).shape c.2.2 = i
  · have same : c.2.2 = u := (digitsOf (scale X).shape).injective
      (Fin.ext (by rw [digitsOf_val,digitsOf_val];exact f))
    have ne : ¬ (l.1=c.1 ∧ z.view.tag (scale X) l.1 (endpoint (X:=X) k₁ l)=c.2.1) := by
      intro j
      exact e (congrArg (coord X) (Prod.ext j.1.symm (Prod.ext j.2.symm same)))
    have zero : slopePart wit c l = 0 := if_neg ne
    rw [zero,ite_self,ite_self]
  have h : keyPos (scale X).shape c.2.2 < i+1 ↔ keyPos (scale X).shape c.2.2 < i := by omega
  exact congrArg (_ + ·) (if_congr h rfl rfl)

def locExpr := Finite.flatten (r "j") (r "c") (r "f")
def addExpr := Finite.slope (r "outer") (r "loc")+r "co"*Finite.feature (r "j") (r "e") (r "f")
def addCmd := block [set "loc" locExpr,put₂ "slope" (r "outer") (r "loc") addExpr]
def scanSlope := times "f" (r "S") addCmd

theorem atSlot (g : Adding p P level z ms q k₁ wit a l
    (keyPos (scale (rounded P p.x.snap)).shape u₀) v) :
    let X := rounded P p.x.snap
    let idx := addAt (p:=p) X z.view k₁ l u₀
    let i := keyPos (scale X).shape u₀
    let b := (v.set "f" i).set "loc" (coord X idx)
    (val b.mem addExpr:ℝ) = tally (slopePart wit idx) (hypNum l+1) := by
  intro X idx i b
  let e := adjEdge (k₁ l.1) l.2
  change ((cell v "2/slope" ⌊num v "outer"⌋₊ ⌊(coord X idx:ℚ)⌋₊ +
    num v "co"*feat v ⌊num v "j"⌋₊ ⌊num v "e"⌋₊ ⌊(i:ℚ)⌋₊:ℚ):ℝ) = _
  rw [g.pair.base.outer,g.axis,g.edge,Nat.floor_natCast,Nat.floor_natCast,Nat.floor_natCast,
    Nat.floor_natCast,Nat.floor_natCast,Rat.cast_add,Rat.cast_mul,g.coeff,tallyNext]
  have old := g.slots idx
  rw [cutValue,if_neg (show ¬keyPos (scale (rounded P p.x.snap)).shape idx.2.2 < keyPos (scale (rounded P p.x.snap)).shape u₀ from lt_irrefl i),add_zero] at old
  have feature := (g.pair.base.book.base.full.2 l.1 e).entry u₀
  refine congrArg₂ (· + ·) old ?_
  change wit.c l.1 e * (feat v l.1.val e.val i:ℝ) = _
  unfold i X
  rw [feature]
  unfold slopePart;dsimp only;rw [if_pos ⟨rfl,rfl⟩];rfl

end FixedPoint.Online.Proof.Rational
