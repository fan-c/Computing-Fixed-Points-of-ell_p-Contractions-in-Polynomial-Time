import Machine.FnProcess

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

set_option maxHeartbeats 1600000 in
theorem newCuts (h : Budget p (rounded P p.x.snap) (boardWidth p P level))
    (g : Measured (rounded P p.x.snap) (t.fixed_push d) ((boardWidth p P level).W 0))
    (data : Table (rounded P p.x.snap) (z.view.valid d) d.val a)
    (axis : num a "j" = d.val) (loc : num a "e" = e.val)
    (start : stops (p:=p) t d ((boardWidth p P level).W 0) e.val a) :
    ∃ v, Runs p extraCuts a v ∧ Wall a v d.val insertKeys ∧
      stops (p:=p) t d ((boardWidth p P level).W 0) (e.val+1) v := by
  let s := scale (rounded P p.x.snap)
  let C := z.view.C s d e
  let label := z.view.tag s d e
  have tag : cell a "2/tag" d.val e.val = s.markNumber label := data.tags e
  have fx : (val (a.set "ja" d.val).mem (Finite.fine (r "j") (r "e")):ℝ) =
      z.view.v s d e := by
    change (cell a "2/fine" ⌊num a "j"⌋₊ ⌊num a "e"⌋₊:ℝ) = _
    rw [axis,loc,Nat.floor_natCast,Nat.floor_natCast];exact data.fine e
  obtain ⟨v,one,f,b⟩ := Between.add start h g axis (axisDigit h d) fx
    ((pushKeys t d _).mpr (.inr (.inr ⟨e,e.isLt,.inl rfl⟩)))
  have ax := (f.same.num "j" (by decide)).trans axis
  have le : (val (v.set "ja" d.val).mem (Finite.pointL (r "j") (r "e")):ℝ) = C.a := by
    change (cell v "2/mark" ⌊num v "j"⌋₊
      ⌊cell v "2/tag" ⌊num v "j"⌋₊ ⌊num v "e"⌋₊⌋₊:ℝ) = _
    rw [ax,f.same.num "e" (by decide),loc,Nat.floor_natCast,Nat.floor_natCast,
      f.same.cell "2/tag" (by decide),tag,Nat.floor_natCast,f.same.cell _ (by decide)]
    exact data.mark label
  obtain ⟨u,two,f₂,b₂⟩ := b.add h g ax (axisDigit h d) le
    ((pushKeys t d _).mpr (.inr (.inr ⟨e,e.isLt,.inr (.inl rfl)⟩)))
  have fr := f.trans f₂
  have ax₂ := (fr.same.num "j" (by decide)).trans axis
  have re : (val (u.set "ja" d.val).mem (Finite.pointR (r "j") (r "e")):ℝ) = C.b := by
    change (cell u "2/upper" ⌊num u "j"⌋₊
      ⌊cell u "2/tag" ⌊num u "j"⌋₊ ⌊num u "e"⌋₊⌋₊:ℝ) = _
    rw [ax₂,fr.same.num "e" (by decide),loc,Nat.floor_natCast,Nat.floor_natCast,
      fr.same.cell "2/tag" (by decide),tag,Nat.floor_natCast,fr.same.cell _ (by decide)]
    exact (data.values label).upper
  obtain ⟨y,three,f₃,b₃⟩ := b₂.add h g ax₂ (axisDigit h d) re
    ((pushKeys t d _).mpr (.inr (.inr ⟨e,e.isLt,.inr (.inr rfl)⟩)))
  exact ⟨y,one.cons (two.cons (three.cons .skip)),fr.trans f₃,
    b₃.copy (.refl (names:=[]) _) (by decide) _ (fun _ h => nextStop (e:=e) h)⟩

end FixedPoint.Online.Proof.Rational
