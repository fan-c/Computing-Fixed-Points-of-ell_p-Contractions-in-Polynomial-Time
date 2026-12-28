import Machine.FnSite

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

def cellKeys := ["ca","cb","width","cells"]

structure InSpan (s : Shape x y) (C : Span) (v : Point S) : Prop where
  left : (num v "ca":ℝ) = C.a
  right : (num v "cb":ℝ) = C.b
  width : (num v "width":ℝ) = C.b-C.a
  count : num v "cells" = s.cells C

theorem bitsLimit (X : Data J) (B : Band (Tariff.Finite.capacity X)) {i : ℕ} :
    (shape X).bits ≤ B.W i :=
  (Nat.le_of_succ_le (Tariff.Finite.fits X).search).trans (B.base _)

theorem spanRun {l r' : E} (h : Budget p X B) (c : Constants p X a)
    (left : (val a.mem l:ℝ) = C.a)
    (right : (val (a.set "ca" (val a.mem l)).mem r':ℝ) = C.b)
    (low : Short (B.W 4) C.a) (high : Short (B.W 4) C.b) :
    ∃ v, Runs p (Finite.cell l r') a v ∧ Same a v cellKeys ∧ InSpan (shape X) C v := by
  let x := val a.mem l
  let y := val (a.set "ca" x).mem r'
  let z := ((a.set "ca" x).set "cb" y).set "width" (y-x)
  let n := (shape X).cells C
  have e : (x:ℝ)=C.a := left
  have f : (y:ℝ)=C.b := right
  have w : ((y-x:ℚ):ℝ) = C.b-C.a := by rw [Rat.cast_sub,f,e]
  have count : val z.mem (ceilE (r "width"/r "mesh")) = (n:ℚ) := by
    change (⌈(y-x)/num a "mesh"⌉₊:ℚ) = _
    rw [Check.up_cast,Rat.cast_div,w,c.mesh];rfl
  have width := store (h.cap (by decide)) (shortSub high low) w
  have small : bitsOK p.W (n:ℚ) := by
    apply fits _ (h.cap (i:=0) (by decide))
    rw [Rat.cast_natCast];exact cellWidth _ _ (bitsLimit X B)
  have test : val (z.set "cells" n).mem (lt 0 (r "cells")) = 1 := by
    change (if 0 < (n:ℚ) then (1:ℚ) else 0) = 1
    have hn : 0 < n := ((shape X).cell_count C).1
    rw [if_pos (by exact_mod_cast hn)]
  have init : Same a (z.set "cells" n) cellKeys :=
    ((((Same.refl _).set (s:="ca") (by decide) _).set (s:="cb") (by decide) _).set
      (s:="width") (by decide) _).set (by decide) _
  exact ⟨_,.cons (.set rfl (store (h.cap (by decide)) low left))
    (.cons (.set rfl (store (h.cap (by decide)) high right))
    (.cons (.set rfl width) (.cons (.set count small) (.cons (.guard test) .skip)))),
    init,e,f,w,rfl⟩

theorem indexWidth (low : Short (B.W 4) C.a) (high : Short (B.W 4) C.b)
    (v : Short (B.W 4) x) :
    Short (B.W 7) (index (shape X) C x) :=
  shortDiv (shortMul (shortSub v low) (cellWidth _ _ (bitsLimit X B)))
    ((shortSub high low).up (B.mono (by decide)))

theorem mixWidth (low : Short (B.W 4) C.a) (high : Short (B.W 4) C.b)
    (v : Short (B.W 4) x) : Short (B.W 8) (fractionAt (shape X) C x) :=
  shortSub (indexWidth low high v) (firstWidth _ _ x (bitsLimit X B))

end FixedPoint.Online.Proof.Rational
