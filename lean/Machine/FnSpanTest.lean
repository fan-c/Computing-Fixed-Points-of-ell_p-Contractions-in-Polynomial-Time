import Machine.FnChargeSite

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

variable (g : Ledger p P level z ms r₀' c₀ l a) (pt : Site (p:=p) a v d x)
include g pt

theorem inSpanTest (label : num v "c" = (scale (rounded P p.x.snap)).markNumber
    (z.view.tag (scale (rounded P p.x.snap)) d e)) :
    val v.mem testSpan = 1 ↔ (z.view.C (scale (rounded P p.x.snap)) d e).mem x := by
  let m := scale (rounded P p.x.snap)
  let t := z.view.tag m d e
  have f := g.readTable pt.same d
  rw [testSpan,Finite.covers,testAnd,testLe,testLe]
  change (cell v "2/mark" ⌊num v "j"⌋₊ ⌊num v "c"⌋₊:ℝ) ≤ (num v "sample":ℝ) ∧
    (num v "sample":ℝ) ≤ (cell v "2/upper" ⌊num v "j"⌋₊ ⌊num v "c"⌋₊:ℝ) ↔ _
  rw [label,pt.axis,pt.sample,Nat.floor_natCast,Nat.floor_natCast,f.mark,(f.values _).upper]
  rfl

theorem extraRead (ix : num v "a" = i.val) (side : num v "side" = sidePos s)
    (label : num v "c" = (scale (rounded P p.x.snap)).markNumber
      (z.view.tag (scale (rounded P p.x.snap)) d (sideEdge ms d i s)))
    (hit : (z.view.C (scale (rounded P p.x.snap)) d (sideEdge ms d i s)).mem x) :
    (val v.mem extra:ℝ) = amountAt ms r₀' l d x i s := by
  let e := sideEdge ms d i s
  let m := scale (rounded P p.x.snap)
  have coef : (cube v "3/coef" i.val d.val (sidePos s):ℝ) = (ms.get i).info.c d e :=
    (g.readRow pt.same i).coef d s
  have f := g.readTable pt.same d
  let q := cube v "3/coef" ⌊num v "a"⌋₊ ⌊num v "j"⌋₊ ⌊num v "side"⌋₊
  change ((cell v "1/posterior" ⌊num v "a"⌋₊ 0 * max q (0-q) *
    cell v "2/penalty" ⌊num v "j"⌋₊ ⌊num v "c"⌋₊:ℚ):ℝ) = _
  unfold q
  rw [ix,pt.axis,side,label,Nat.floor_natCast,Nat.floor_natCast,Nat.floor_natCast,Nat.floor_natCast,
    zero_sub,Rat.cast_mul,Rat.cast_mul,Rat.cast_max,Rat.cast_neg,← abs_eq_max_neg,
    coef,g.weight pt.same,(f.values _).penalty,amountAt]
  rw [View.error,flag_yes hit,mul_one]
  rfl

end FixedPoint.Online.Proof.Rational
