import Machine.FnEdges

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

theorem tallyWidth {D : ℕ} [NeZero D] {X : Data (Fin D)} {B : Band (Tariff.Finite.capacity X)}
    {f : Hyp (Fin D) → ℝ} (sz : ∀ i, Short (64*B.W 12) (f i)) (i : ℕ) :
    Short (B.W 13) (tally f i) ∧ Short (B.W 13) (8*tally f i) := by
  have lit : Short (B.W 12) (8:ℝ) := by simpa using shortLit (n:=8) (l:=12) B (by decide)
  let t := Finset.univ.filter (fun j : Hyp (Fin D) => hypNum j < i)
  have small := Short.sum t f (fun j _ => sz j)
  have eq := Nat.mul_le_mul (t.card_le_univ.trans (sideCount X))
    (show 64*B.W 12+1 ≤ 64*B.W 12+64 by omega)
  exact ⟨small.up (le_trans (by omega) (enlarge B 12)),
    (lit.mul small).up (le_trans (by omega) (enlarge B 12))⟩

variable (g : Paired p P level z ms q k₁ wit a)
include g
theorem Paired.costSize (l : Hyp (Fin p.x.d)) (i : ℕ) :
    Short ((boardWidth p P level).W 13) (tally (costPart wit q l) i) := by
  let B := boardWidth p P level
  refine (tallyWidth (B:=B) (f:=costPart wit q l) (fun j => ?_) i).1
  let e := adjEdge (k₁ j.1) j.2
  have w := (g.base.size.total j.1 e l).up (B.mono (by decide : 4 ≤ 12))
  exact ((g.width j.1 e).mul w).up (by unfold B;omega)

theorem Paired.slopeSize (c : View.Coord (scale (rounded P p.x.snap))) (i : ℕ) :
    Short ((boardWidth p P level).W 13) (tally (slopePart wit c) i) := by
  let B := boardWidth p P level
  refine (tallyWidth (B:=B) (f:=slopePart wit c) (fun j => ?_) i).1
  unfold slopePart
  dsimp only
  split
  · let e := adjEdge (k₁ j.1) j.2
    have w := (g.base.size.basis j.1 e c.2.2).up (B.mono (by decide : 2 ≤ 12))
    exact ((g.width j.1 e).mul w).up (by unfold B;omega)
  exact Bits.zero.up (Nat.zero_le _)

theorem Paired.offsetSize (h : Budget p (rounded P p.x.snap) (boardWidth p P level))
    (rd : Game.Ready z) (i : ℕ) :
    Short ((boardWidth p P level).W 13) (tally (offsetPart wit) i) ∧
    Short ((boardWidth p P level).W 13) (8*tally (offsetPart wit) i) := by
  let B := boardWidth p P level
  let X := rounded P p.x.snap
  have u := Game.restart rd ((gameSize (p:=p) P level).trans (B.mono (by decide : 0 ≤ 1)))
    (loaded h) (Tariff.Finite.fits X)
  let r := (u (Bits.frame (B.W 1)) (fun e => e)).some
  refine tallyWidth (B:=B) (f:=offsetPart wit) (fun j => ?_) _
  let e := adjEdge (k₁ j.1) j.2
  have z := (stepWidth B 1 (by decide) (r.mean j.1 e)).up (B.mono (by decide : 2 ≤ 12))
  exact ((absWidth (g.width j.1 e)).mul z).up (by unfold B;omega)

end FixedPoint.Online.Proof.Rational
