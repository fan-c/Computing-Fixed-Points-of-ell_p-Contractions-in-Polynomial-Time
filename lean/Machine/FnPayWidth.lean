import Machine.FnAmounts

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

variable (g : Report p P level z ms r₀' c₀ a)
    (h : Budget p (rounded P p.x.snap) (boardWidth p P level))
    (old : Measured (rounded P p.x.snap) (z.axis d) ((boardWidth p P level).W 0))
include g h old

theorem amountWidth (l : Hyp (Fin p.x.d)) (x : ℝ) (i : Fin ms.length) (b : Bool) :
    Short (3*(boardWidth p P level).W 16) (amountAt ms r₀' l d x i b) := by
  let B := boardWidth p P level
  let s := scale (rounded P p.x.snap)
  let e := sideEdge ms d i b
  have u : Short (B.W 16) |(ms.get i).info.c d e| :=
    (absWidth ((g.book.rows i).coeffWidth d e)).up (B.mono (by decide))
  have v : Short (B.W 16) (z.view.error s d e x) := by
    by_cases hx : (z.view.C s d e).mem x
    · rw [View.error,flag_yes hx,mul_one]
      exact (penaltyShort h old (z.view.valid d) (z.view.tag s d e)).up (B.mono (by decide))
    rw [View.error,flag_no hx,mul_zero]
    exact Bits.zero.up (Nat.zero_le _)
  exact (((g.postWidth l i).mul u).mul v).up (by unfold B;omega)

theorem throughWidth (l : Hyp (Fin p.x.d)) (x : ℝ) (i : ℕ) :
    Short ((boardWidth p P level).W 17) (through ms r₀' l d x i) := by
  refine partialSize (boardWidth p P level) g.card (l:=16) (f:=rowAmount ms r₀' l d x)
    (fun i => ?_) Fin.val i
  have pos := (Tariff.Finite.capacity (rounded P p.x.snap)).ample.trans ((boardWidth p P level).base 16)
  exact ((amountWidth g h old l x i false).add (amountWidth g h old l x i true)).up (by omega)

theorem leftAmtWidth (l : Hyp (Fin p.x.d)) (x : ℝ) (i : Fin ms.length) :
    Short ((boardWidth p P level).W 18)
      (through ms r₀' l d x i.val + amountAt ms r₀' l d x i false) := by
  exact shortAdd (throughWidth g h old l x i.val)
    ((amountWidth g h old l x i false).up (le_trans (by omega) (enlarge (boardWidth p P level) 16)))

end FixedPoint.Online.Proof.Rational
