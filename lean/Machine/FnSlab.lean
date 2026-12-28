import Machine.FnKeyPacket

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

def fineArg := (r "g"-r "perp")*at₂ "lambda" (r "j") (r "f")
def finePos := 1+r "j"*r "S"+r "f"
def sendSlab := times "f" (r "S") (send finePos fineArg)
def sliceOff (X : Data (Fin p.x.d)) (j : Fin p.x.d) := 1+j.val*dim (scale X).shape
def gradVal (X : Data (Fin p.x.d)) {b : FixedPoint.State (Fin p.x.d)} (w : View b)
    (k : Fin p.x.d → Fin (scale X).N) (x : Inner.Key (scale X).shape → ℝ) (j : Fin p.x.d)
    (u : (scale X).shape.Key) :=
  (Gval (p:=p) X w k x j-normalVal (p:=p) X w k x j) *
    (scale X).shape.φI (cellAt (scale X) w k j) (sites (scale X) w k x j) u

variable (g : FaceInput p P level z ms q k₁ x₁ d m a)
include g
theorem FaceInput.width (u : (scale (rounded P p.x.snap)).shape.Key) :
    Short ((boardWidth p P level).W 10) (gradVal (p:=p) (rounded P p.x.snap) z.view k₁ x₁ d u) := by
  let B := boardWidth p P level
  have t := (g.site.entry u).2.up (B.mono (by decide : 8 ≤ 9))
  exact ((g.small.sub g.narrow).mul t).up (le_trans (by unfold B;omega) (enlarge B 9))

set_option maxHeartbeats 1500000 in
theorem FaceInput.send (h : Budget p (rounded P p.x.snap) (boardWidth p P level))
    (axis : num a "j" = d.val)
    (gg : (num a "g":ℝ) = Gval (p:=p) (rounded P p.x.snap) z.view k₁ x₁ d)
    (perp : (num a "perp":ℝ) = normalVal (p:=p) (rounded P p.x.snap) z.view k₁ x₁ d) :
    let X := rounded P p.x.snap
    ∃ v, Runs p sendSlab a v ∧ Chunk (scale X).shape a (sliceOff (p:=p) X d)
      (gradVal (p:=p) X z.view k₁ x₁ d) (dim (scale X).shape) v := by
  intro X
  have basis : num a "S" = dim (scale X).shape := by rw [dimEq];exact g.base.const.basis
  have room : dim (scale X).shape ≤ p.K := by rw [dimEq];exact (Tariff.Finite.fits X).basis.trans h.fuel
  refine emitChunk (idx:=finePos) (arg:=fineArg) _ (by rw [reg,basis,Nat.floor_natCast])
    room (h.cap (by decide)) g.width ?_
  intro k v f i
  constructor
  · change 1+num v "j"*num v "S"+num v "f" = _
    rw [f.num "j" (by decide),f.num "S" (by decide),axis,basis,i,sliceOff]
    push_cast;rfl
  change (((num v "g"-num v "perp")*cell v "2/lambda" ⌊num v "j"⌋₊ ⌊num v "f"⌋₊:ℚ):ℝ) = _
  rw [f.num "g" (by decide),f.num "perp" (by decide),f.num "j" (by decide),
    f.cell _ (by decide),axis,i,Nat.floor_natCast,Nat.floor_natCast,
    Rat.cast_mul,Rat.cast_sub,gg,perp,(g.site.entry k).1]
  rfl

end FixedPoint.Online.Proof.Rational
