import Machine.FnMinLabel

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

theorem Gradient.store (g : Gradient p P level z ms q k₁ wit a)
    (label : cell a "1/label" ms.length 0 = hypNum l) :
    StoredMove (rounded P p.x.snap) (boardWidth p P level) z.view a ms.length ⟨l,k₁,wit⟩ := by
  refine ⟨label,fun d => (g.pair.base.keys d).2,g.pair.entries,g.offset,
    fun d t k => g.slope (d,t,k),g.pair.width,g.size,?_⟩
  intro c
  have h := g.pair.slopeSize c (Fintype.card (Hyp (Fin p.x.d)))
  rw [slopeEq] at h;exact h

def sendRowPos := 1+r "u"*r "linear"+r "a"
def sendRowArg := eq (r "u") (Finite.label (r "outer"))*Finite.slope (r "outer") (r "a")
def sendRowCmd := send sendRowPos sendRowArg
def rowWireLoop := times "u" (r "hyps") (times "a" (r "linear") sendRowCmd)
def rowWireNames := ["1/wire","a","u"]

section
variable {D : ℕ} [NeZero D] {X : Data (Fin D)} {B : Band (Tariff.Finite.capacity X)}
  {b₀ : FixedPoint.State (Fin D)} {w₀ : View b₀} {d : Fin D} {t : (Design.scale X).Mark}
  {l : Hyp (Fin D)}

open Dialog Check


variable {move : w₀.Move (scale X)}

theorem StoredMove.width (g : StoredMove X B w₀ a m move) (i : View.Key (scale X)) :
    Short (B.W 13) ((w₀.rows (scale X)).g move i) := by
  change Short _ (if move.label=i.1 then _ else 0)
  split
  · exact g.slopeWidth _
  exact Bits.zero.up (Nat.zero_le _)

theorem readRow (g : StoredMove X B w₀ a m move) (idx : num a "outer" = m)
    (l : Hyp (Fin D)) (i : View.Coord (scale X)) (lab : num a "u" = hypNum l) (j : num a "a" = coord X i) :
    (val a.mem sendRowArg:ℝ) = (w₀.rows (scale X)).g move (l,i) := by
  change (((if num a "u" = cell a "1/label" ⌊num a "outer"⌋₊ 0 then (1:ℚ) else 0) *
    cell a "2/slope" ⌊num a "outer"⌋₊ ⌊num a "a"⌋₊:ℚ):ℝ) =
    if move.label=l then w₀.axisSlope (scale X) move i else 0
  rw [idx,lab,j,Nat.floor_natCast,Nat.floor_natCast,g.label]
  by_cases e : move.label=l
  · rw [if_pos (by rw [e]),one_mul,if_pos e];exact g.slope _ _ _
  rw [if_neg (fun t => e (hypInject (Nat.cast_injective (R:=ℚ) t.symm))),zero_mul,Rat.cast_zero,if_neg e]

end
end FixedPoint.Online.Proof.Rational
