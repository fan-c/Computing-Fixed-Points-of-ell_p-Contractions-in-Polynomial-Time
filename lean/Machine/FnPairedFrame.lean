import Machine.FnCoordinate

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

variable (g : Paired p P level z ms q k₁ wit a)
include g
theorem Paired.copy {names : List String} (f : Same a v names) (ok : ∀ s ∈ pickKeys, s ∉ names) :
    Paired p P level z ms q k₁ wit v :=
  ⟨g.base.copy f ok,fun d s => (congrArg Rat.cast (f.heap _ (ok _ (by decide)) _ _ _)).trans
    (g.entries d s),g.width⟩

theorem Paired.write {s : String} (e : s ∈ ["2/slope","1/intercept","1/label"]) (j : ℕ) (x : ℚ) :
    Paired p P level z ms q k₁ wit (a.write ⟨s,ms.length,j,0⟩ x) := by
  have f : Same a (a.write ⟨s,ms.length,j,0⟩ x) ["2/slope","1/intercept","1/label"] :=
    (Same.refl _).write e _ _ _
  refine ⟨refreshPicked g.base f (by decide) ?_,fun d s =>
    (congrArg Rat.cast (f.heap _ (by decide) _ _ _)).trans (g.entries d s),g.width⟩
  intro i lt name _ t k
  rw [cubeAfter,if_neg (fun u => lt.ne u.2.1)]

theorem Paired.readKey (d : Fin p.x.d) (s : Bool) (ax : num a "j" = d.val)
    (side : num a "side" = sidePos s) :
    val a.mem (Finite.key (r "outer") (r "j")+r "side") = (adjEdge (k₁ d) s).val := by
  change cell a "2/key" ⌊num a "outer"⌋₊ ⌊num a "j"⌋₊ + num a "side" = _
  rw [g.base.outer,ax,side,Nat.floor_natCast,Nat.floor_natCast,(g.base.keys d).2,adjVal,Nat.cast_add]

theorem Paired.readCoef (d : Fin p.x.d) (s : Bool) (ax : num a "j" = d.val)
    (side : num a "side" = sidePos s) :
    (val a.mem (Finite.coef (r "outer") (r "j") (r "side")):ℝ) =
      wit.c d (adjEdge (k₁ d) s) := by
  change (cube a "3/coef" ⌊num a "outer"⌋₊ ⌊num a "j"⌋₊ ⌊num a "side"⌋₊:ℝ) = _
  rw [g.base.outer,ax,side,Nat.floor_natCast,Nat.floor_natCast,Nat.floor_natCast]
  exact g.entries d s

theorem Paired.readTag (d : Fin p.x.d) (e : (scale (rounded P p.x.snap)).Edge)
    (ax : num a "j" = d.val) (edge : num a "e" = e.val) :
    let X := rounded P p.x.snap
    val a.mem (Finite.tag (r "j") (r "e")) = (scale X).markNumber (z.view.tag (scale X) d e) := by
  intro X
  change cell a "2/tag" ⌊num a "j"⌋₊ ⌊num a "e"⌋₊ = _
  rw [ax,edge,Nat.floor_natCast,Nat.floor_natCast];exact (g.base.book.base.full.1.2 d).tags e

theorem Paired.readMean (d : Fin p.x.d) (e : (scale (rounded P p.x.snap)).Edge)
    (ax : num a "j" = d.val)
    (tag : num a "c" = (scale (rounded P p.x.snap)).markNumber
      (z.view.tag (scale (rounded P p.x.snap)) d e)) :
    (val a.mem (Finite.mean (r "j") (r "c")):ℝ) = z.view.mean (scale (rounded P p.x.snap)) d e := by
  change (cell a "2/mean" ⌊num a "j"⌋₊ ⌊num a "c"⌋₊:ℝ) = _
  rw [ax,tag,Nat.floor_natCast,Nat.floor_natCast]
  exact ((g.base.book.base.full.1.2 d).values _).mean

end FixedPoint.Online.Proof.Rational
