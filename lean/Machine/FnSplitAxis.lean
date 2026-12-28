import Machine.FnNewCuts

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

def splitKeys := "e" :: insertKeys
def openBins : List C := [insertKnot (r "j") (Finite.med (r "j")),
  times "e" (r "N"+1) extraCuts]

set_option maxHeartbeats 1800000 in
theorem splitAxis (h : Budget p (rounded P p.x.snap) (boardWidth p P level))
    (g₀ : Measured (rounded P p.x.snap) (z.axis d) ((boardWidth p P level).W 0))
    (g : Measured (rounded P p.x.snap) (t.fixed_push d) ((boardWidth p P level).W 0))
    (data : Table (rounded P p.x.snap) (z.view.valid d) d.val a)
    (ax : Axis a d.val (z.axis d)) (axis : num a "j" = d.val)
    (count : num a "N" = (scale (rounded P p.x.snap)).N) :
    ∃ v, Front p openBins a v ∧ Wall a v d.val splitKeys ∧
      SplitReads v d.val (z.axis d) (t.fixed_push d) := by
  let s := scale (rounded P p.x.snap)
  let w := (boardWidth p P level).W 0
  have b := startBetween (V:=t.fixed_push d) g₀ ax (fun _ x => (pushKeys t d _).mpr (.inl x))
  have med : (val (a.set "ja" d.val).mem (Finite.med (r "j")):ℝ) = z.view.m d := by
    change (cell a "1/med" ⌊num a "j"⌋₊ 0:ℝ) = _
    rw [axis,Nat.floor_natCast];exact data.med
  obtain ⟨v,run,f,b₀⟩ := b.add h g axis (axisDigit h d) med
    ((pushKeys t d _).mpr (.inr (.inl rfl)))
  let I (k : ℕ) (u : Point S) := Wall a u d.val splitKeys ∧ stops (p:=p) t d w k u
  have init : I 0 v := by
    refine ⟨f.more (by decide),b₀.copy (.refl (names:=[]) _) (by decide) _ ?_⟩
    rintro x (e|⟨i,hi,_⟩)
    · exact .inr e
    omega
  have cnt : ⌊val v.mem (r "N"+1)⌋₊ = s.N+1 := by
    change ⌊num v "N"+1⌋₊ = _
    rw [f.same.num _ (by decide),count,← Nat.cast_succ,Nat.floor_natCast]
  have body (i : ℕ) (hi : i < s.N+1) (u : Point S) (pre : I i u) :
      ∃ y, Runs p extraCuts (u.set "e" i) y ∧ I (i+1) y := by
    have fr : Wall a (u.set "e" i) d.val splitKeys := pre.1.set (by decide) (by decide) _
    have sm : Same u (u.set "e" i) ["e"] := (Same.refl _).set (by decide) _
    have c := data.copy (v:=u.set "e" i) (fun t e _ _ =>
      fr.same.cell _ ((by decide : ∀ t ∈ arrays, t ∉ splitKeys) t e) _ _)
    obtain ⟨y,path,f',out⟩ := newCuts (e:=⟨i,hi⟩) h g c
      ((fr.same.num "j" (by decide)).trans axis) rfl (Between.copy pre.2 sm (by decide) _ (fun _ => id))
    exact ⟨y,path,fr.trans (f'.more (by decide)),out⟩
  obtain ⟨y,all,f',result⟩ := iterate (s:="e") (R:=I) cnt
    ((Tariff.Finite.fits (rounded P p.x.snap)).edges.trans h.fuel) init body
  exact ⟨y,.cons run (.cons all .nil),f',finishStops result g⟩

end FixedPoint.Online.Proof.Rational
