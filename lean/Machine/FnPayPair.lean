import Machine.FnPaySide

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

variable (h : Budget p (rounded P p.x.snap) (boardWidth p P level))
    (g : Ledger p P level z ms r₀' c₀ l a)
    (old : Measured (rounded P p.x.snap) (z.axis d) ((boardWidth p P level).W 0))
include h g old

set_option maxHeartbeats 1800000 in
theorem doPair (pt : Site (p:=p) a v d x)
    (ix : num v "a" = i.val) (key : num v "k" = ((ms.get i).index d).val)
    (current : (num v "resid":ℝ) = through ms r₀' l d x i.val) :
    ∃ u, Runs p (times "side" 2 paySide) v u ∧ Same v u sideKeys ∧
      (num u "resid":ℝ) = through ms r₀' l d x (i.val+1) := by
  have two : 2 ≤ p.K := le_trans (by decide : 2 ≤ 1024)
    ((Tariff.Finite.capacity _).ample.trans h.fuel)
  have den : Same v (v.set "side" (0:ℕ)) ["side"] := (Same.refl _).set (by decide) _
  obtain ⟨u,left,fr,r₁⟩ := doSide (s:=false) h g
    (pt.more den (by decide) (by decide) (by decide)) ix key rfl current
    (leftAmtWidth g.report h old l x i)
  have all := (den.more (ys:=sideKeys) (by decide)).trans fr
  have den₂ : Same v (u.set "side" (1:ℕ)) sideKeys := all.set (by decide) _
  have width := (throughWidth g.report h old l x (i.val+1)).up
    ((boardWidth p P level).mono (by decide : 17 ≤ 18))
  rw [throughNext,rowAmount,← add_assoc] at width
  obtain ⟨y,right,f,r₂⟩ := doSide (i:=i) (s:=true) h g
    (pt.more den₂ (by decide) (by decide) (by decide))
    ((den₂.num _ (by decide)).trans ix) ((den₂.num _ (by decide)).trans key) rfl
    (show (num (u.set "side" (1:ℕ)) "resid":ℝ) = _ from r₁) width
  refine ⟨y,twoSides two left right,den₂.trans f,?_⟩
  rw [r₂,throughNext,rowAmount,add_assoc]

end FixedPoint.Online.Proof.Rational
