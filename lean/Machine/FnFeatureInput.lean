import Machine.FnFeatureCopy

noncomputable section
namespace FixedPoint.Online.Proof.Rational
open Bits Cells Selection RatGame
variable {S : Type} {p : Env S} {a v u : Point S} {m n i j k w : ℕ}
  {b : Tariff.Size} {D : Band b} {x y r₀ : ℝ}

open Design
variable [NeZero p.x.d] {P : Problem (Fin p.x.d)} {level : ℕ}
  {z : Bank (Design.scale (rounded P p.x.snap)) (n+1)}

def protect := baseKeys ++ arrays

theorem Complete.copy {names : List String} (g : Complete p P level n z a)
    (f : Same a v names) (ok : ∀ s ∈ protect, s ∉ names) : Complete p P level n z v :=
  ⟨g.1.frame f (fun _ e => ok _ (List.mem_append_left _ e)),fun j =>
    (g.2 j).copy (fun s e _ _ => f.cell _ (ok s (List.mem_append_right _ e)) _ _)⟩

def boundsCmd := Finite.cell (Finite.pointL (r "j") (r "e")) (Finite.pointR (r "j") (r "e"))
def siteKeys := cellKeys ++ indexKeys

variable {d : Fin p.x.d} {e : (Design.scale (rounded P p.x.snap)).Edge}

set_option maxHeartbeats 1800000 in
theorem boundsRun (h : Budget p (rounded P p.x.snap) (boardWidth p P level))
    (g : Measured (rounded P p.x.snap) (z.axis d) ((boardWidth p P level).W 0))
    (data : Complete p P level n z a) (axis : num a "j" = d.val) (loc : num a "e" = e.val) :
    let X := rounded P p.x.snap
    let s := Design.scale X
    let C := z.view.C s d e
    ∃ v, Runs p boundsCmd a v ∧ Same a v cellKeys ∧ InSpan (shape X) C v ∧
      Short ((boardWidth p P level).W 4) C.a ∧ Short ((boardWidth p P level).W 4) C.b := by
  intro X s C
  let t := z.view.tag s d e
  have table := data.2 d
  have tag : cell a "2/tag" d.val e.val = s.markNumber t := table.tags e
  have l : (val a.mem (Finite.pointL (r "j") (r "e")):ℝ) = C.a := by
    change (cell a "2/mark" ⌊num a "j"⌋₊
      ⌊cell a "2/tag" ⌊num a "j"⌋₊ ⌊num a "e"⌋₊⌋₊:ℝ) = _
    rw [axis,loc,Nat.floor_natCast,Nat.floor_natCast,tag,Nat.floor_natCast]
    exact table.mark t
  have r' : (val (a.set "ca" (val a.mem (Finite.pointL (r "j") (r "e")))).mem
      (Finite.pointR (r "j") (r "e")):ℝ) = C.b := by
    let x := a.set "ca" (val a.mem (Finite.pointL (r "j") (r "e")))
    change (cell x "2/upper" ⌊num a "j"⌋₊
      ⌊cell x "2/tag" ⌊num a "j"⌋₊ ⌊num a "e"⌋₊⌋₊:ℝ) = _
    have f : Same a x ["ca"] := (Same.refl _).set (by decide) _
    rw [axis,loc,Nat.floor_natCast,Nat.floor_natCast,f.cell "2/tag" (by decide),
      f.cell "2/upper" (by decide),tag,Nat.floor_natCast]
    exact (table.values t).upper
  have low : Short ((boardWidth p P level).W 4) C.a := markWidth g (z.view.valid d) t
  have high : Short ((boardWidth p P level).W 4) C.b := nextWidth g (z.view.valid d) t
  obtain ⟨v,path,fr,c⟩ := spanRun (C:=C) (l:=Finite.pointL (r "j") (r "e"))
    (r':=Finite.pointR (r "j") (r "e")) h data.1.constants l r' low high
  exact ⟨v,path,fr,c,low,high⟩

def featureSite := [boundsCmd] ++ indexCmd

set_option maxHeartbeats 1800000 in
theorem featureLocation (h : Budget p (rounded P p.x.snap) (boardWidth p P level))
    (g : Measured (rounded P p.x.snap) (z.axis d) ((boardWidth p P level).W 0))
    (data : Complete p P level n z a) (axis : num a "j" = d.val) (loc : num a "e" = e.val) :
    let X := rounded P p.x.snap
    let s := Design.scale X
    let C := z.view.C s d e
    let x := z.view.v s d e
    ∃ v, Front p featureSite a v ∧ Same a v siteKeys ∧
      Pieces (shape X) C ((boardWidth p P level).W 1) v ∧
      num v "first" = firstCell (shape X) C x ∧
      (num v "index":ℝ) = index (shape X) C x ∧ Short ((boardWidth p P level).W 8)
        (fractionAt (shape X) C x) := by
  intro X s C x
  obtain ⟨u,run,f,r,low,high⟩ := boundsRun (d:=d) (e:=e) h g data axis loc
  have left : num u "j" = d.val := (f.num _ (by decide)).trans axis
  have right : num u "e" = e.val := (f.num _ (by decide)).trans loc
  have value : (cell u "2/fine" d.val e.val:ℝ) = x := by
    rw [f.cell _ (by decide)];exact (data.2 d).fine e
  have w : Short ((boardWidth p P level).W 4) x := fineWidth g (z.view.valid d) e
  obtain ⟨v,go,k,first,idx⟩ := indexRun h r left right value low high w
  have fr : Same a v siteKeys := (f.more (by decide)).trans (k.more (by decide))
  have count : num v "cells" = (shape X).cells C := (k.num _ (by decide)).trans r.count
  have pieces := Geometry.produced_table data.1.table count (fr.num _ (by decide))
    (fun _ => ⟨fr.cell "1/startOf" (by decide) _ _,fr.cell "1/endOf" (by decide) _ _⟩)
  exact ⟨v,.cons run go,fr,pieces,first,idx,mixWidth low high w⟩

end FixedPoint.Online.Proof.Rational
