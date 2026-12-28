import Machine.FnPosition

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

open Draft
variable {C : Span}

def indexExpr := (Finite.fine (r "j") (r "e")-r "ca")*r "cells"/r "width"
def indexCmd := [set "index" indexExpr,set "first" (lo (r "cells"-1) (floorE (r "index")))]
def indexKeys := ["index","first"]

theorem firstFormula (s : Shape r₀ y) (C : Span) {z : ℚ} (v : (z:ℝ) = index s C x) :
    min ((s.cells C:ℚ)-1) ⌊z⌋₊ = (firstCell s C x:ℚ) := by
  rw [firstCell,Nat.cast_min,Nat.cast_sub (s.cell_count C).1,Nat.cast_one,Check.down_cast,v]

theorem indexRun (h : Budget p X B) (c : InSpan (shape X) C a)
    (axis : num a "j" = j) (loc : num a "e" = i) (e : (cell a "2/fine" j i:ℝ) = x)
    (low : Short (B.W 4) C.a) (high : Short (B.W 4) C.b) (w : Short (B.W 4) x) :
    ∃ v, Front p indexCmd a v ∧ Same a v indexKeys ∧
      num v "first" = firstCell (shape X) C x ∧ (num v "index":ℝ) = index (shape X) C x := by
  let z := val a.mem indexExpr
  let n := firstCell (shape X) C x
  have eq : (z:ℝ) = index (shape X) C x := by
    change (((cell a "2/fine" ⌊num a "j"⌋₊ ⌊num a "e"⌋₊-num a "ca")*num a "cells"/num a "width":ℚ):ℝ) = _
    rw [axis,loc,Nat.floor_natCast,Nat.floor_natCast,Rat.cast_div,Rat.cast_mul,
      Rat.cast_sub,e,c.left,c.count,Rat.cast_natCast,c.width];rfl
  have addr : val (a.set "index" z).mem (lo (r "cells"-1) (floorE (r "index"))) = n := by
    change min (num a "cells"-1) (⌊z⌋₊:ℚ) = _
    rw [c.count];exact firstFormula _ _ eq
  have A := store (h.cap (by decide)) (indexWidth low high w) eq
  have E : bitsOK p.W (n:ℚ) := by
    apply fits _ (h.cap (i:=0) (by decide))
    rw [Rat.cast_natCast];exact firstWidth _ _ _ (bitsLimit X B)
  exact ⟨(a.set "index" z).set "first" n,.cons (.set rfl A) (.cons (.set addr E) .nil),
    ((Same.refl _).set (s:="index") (by decide) _).set (by decide) _,rfl,eq⟩

theorem phiSize {s : Shape r₀ y} (g : Pieces s C w a)
    (u : s.Site) (mix : Short i u.t) (k : s.Key) :
    Short (phiWidth i (termWidth (thetaBits w) s.n)) (s.φI C u k) :=
  ((Bits.one.sub mix).mul (feature_bound g _ k)).add (mix.mul (feature_bound g _ k))

theorem dimEq (s : Shape r₀ y) : dim s = Fintype.card s.Key := by
  simp only [dim,Shape.Key,Shape.Tag,Fintype.card_prod,Fintype.card_bool,
    Fintype.card_fin,Fintype.card_option]

theorem fineWidth (g : Measured X u₀ (B.W 0)) (m : u₀.Models st d) (e : (scale X).Edge) :
    Short (B.W 4) ((scale X).edge m e) := by
  apply Short.up _ (B.mono (by decide : 0 ≤ 4))
  apply g.inverse m _ ((scale X).inside m e)
  rw [RatGame.Scale.edge,(m.edgeAt (scale X).pos e.val _).property.2]
  exact Game.base_fine X e.val

end FixedPoint.Online.Proof.Rational
