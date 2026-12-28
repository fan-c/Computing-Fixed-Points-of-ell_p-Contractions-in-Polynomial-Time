import Machine.FnSpanTest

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

omit [NeZero p.x.d] in
theorem twoSides {c : C} (lim : 2 ≤ p.K)
    (left : Runs p c (a.set "side" (0:ℕ)) v)
    (right : Runs p c (v.set "side" (1:ℕ)) u) :
    Runs p (times "side" 2 c) a u := by
  let m : ℕ → Point S := fun j => if j=0 then a else if j=1 then v else u
  refine Runs.loop (m:=m) (n:=2) ?_ lim ?_
  · change ⌊(2:ℚ)⌋₊ = 2;norm_num
  intro i hi
  interval_cases i
  · exact left
  exact right

set_option maxHeartbeats 1500000 in
theorem doSide (h : Budget p (rounded P p.x.snap) (boardWidth p P level))
    (g : Ledger p P level z ms r₀' c₀ l a) (pt : Site (p:=p) a v d x)
    (ix : num v "a" = i.val) (key : num v "k" = ((ms.get i).index d).val)
    (side : num v "side" = sidePos s) (current : (num v "resid":ℝ) = y)
    (width : Short ((boardWidth p P level).W 18) (y + amountAt ms r₀' l d x i s)) :
    ∃ u, Runs p paySide v u ∧ Same v u sideKeys ∧
      (num u "resid":ℝ) = y + amountAt ms r₀' l d x i s := by
  let X := rounded P p.x.snap
  let e := sideEdge ms d i s
  let L := z.view.tag (scale X) d e
  let idx := (scale X).markNumber L
  let u := v.set "c" idx
  have fit : idx ≤ p.W :=
    (markPos L).le.trans ((Tariff.Finite.fits X).marks.trans h.digit)
  have put : Runs p (set "c" sideTag) v u := .set (sideTagEq g pt key side) (fit_nat (p:=p) fit)
  have fr : Same v u sideKeys := (Same.refl _).set (by decide) _
  have pt' := pt.more fr (by decide) (by decide) (by decide)
  have test := inSpanTest (e:=e) g pt' (show num u "c" = idx from rfl)
  by_cases hit : (z.view.C (scale X) d e).mem x
  · have valQ := extraRead (i:=i) (s:=s) g pt' (show num u "a" = _ from ix)
      (show num u "side" = _ from side) (show num u "c" = idx from rfl) hit
    have result : (val u.mem (r "resid"+extra):ℝ) = y + amountAt ms r₀' l d x i s := by
      change ((num v "resid"+val u.mem extra:ℚ):ℝ) = _
      rw [Rat.cast_add,current,valQ]
    exact ⟨_,put.cons ((Walk.ifYes (test.mpr hit) (setReal width (h.cap (by decide)) result)).cons
      .skip),fr.set (by decide) _,result⟩
  refine ⟨u,put.cons ((Walk.ifNo (test.not.mpr hit)).cons .skip),fr,?_⟩
  change (num v "resid":ℝ) = _
  have zero : z.view.error (scale X) d e x = 0 := by rw [View.error,flag_no hit,mul_zero]
  change _ = y + _ * z.view.error (scale X) d e x
  rw [current,zero,mul_zero,add_zero]

end FixedPoint.Online.Proof.Rational
