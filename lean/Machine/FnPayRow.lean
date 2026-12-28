import Machine.FnPayPair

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

omit h old in
theorem setHit (pt : Site (p:=p) a v d x) (key : num v "k" = ((ms.get i).index d).val)
    (pos : 0 < post ms r₀' l i) (cur : (num v "incidence":ℝ) = flag (touched ms r₀' l d x i.val)) :
    ∃ u, Runs p (onlyIf testRow (set "incidence" 1)) v u ∧ Same v u ["incidence"] ∧
      (num u "incidence":ℝ) = flag (touched ms r₀' l d x (i.val+1)) := by
  have test := rowTest (i:=i) g pt key
  by_cases e : rowHit ms d x i
  · refine ⟨v.set "incidence" 1,Walk.ifYes (test.mpr e) (.set rfl (fit_one _)),
      (Same.refl _).set (by decide) _,?_⟩
    change ((1:ℚ):ℝ) = _
    rw [Rat.cast_one,flag_yes ((touchNext ms r₀' l d x i).mpr (.inr ⟨pos,e⟩))]
  exact ⟨v,Walk.ifNo (test.not.mpr e),.refl _,by rw [cur,touchNext,and_iff_right pos,or_iff_left e]⟩

set_option maxHeartbeats 1800000 in
theorem doRow (pt : Site (p:=p) a v d x) (ix : num v "a" = i.val)
    (cur : (num v "incidence":ℝ) = flag (touched ms r₀' l d x i.val))
    (current : (num v "resid":ℝ) = through ms r₀' l d x i.val) :
    ∃ u, Runs p checkRow v u ∧ Same v u chargeKeys ∧
      (num u "incidence":ℝ) = flag (touched ms r₀' l d x (i.val+1)) ∧
      (num u "resid":ℝ) = through ms r₀' l d x (i.val+1) := by
  have test := positiveRow (i:=i) g pt ix
  by_cases pos : 0 < post ms r₀' l i
  · let k := (ms.get i).index d
    let b := v.set "k" k.val
    have len : k.val ≤ p.W := (Nat.le_of_lt k.isLt).trans
      ((Nat.le_succ _).trans ((Tariff.Finite.fits (rounded P p.x.snap)).edges.trans h.digit))
    have setK : Runs p (set "k" chosenKey) v b :=
      .set (chosenRead (i:=i) g pt ix) (fit_nat (p:=p) len)
    have f : Same v b ["k"] := (Same.refl _).set (by decide) _
    obtain ⟨u,hit,fr,val⟩ := setHit (i:=i) g (pt.more f (by decide) (by decide) (by decide)) rfl pos cur
    have all := (f.more (ys:=["k","incidence"]) (by decide)).trans (fr.more (by decide))
    obtain ⟨y,run,fin,ans⟩ := doPair (i:=i) h g old (pt.more all (by decide) (by decide) (by decide))
      ((all.num _ (by decide)).trans ix) (fr.num _ (by decide))
      (by rw [all.num _ (by decide),current])
    exact ⟨y,Walk.ifYes (test.mpr pos) (setK.cons (hit.cons (run.cons .skip))),
      (all.more (by decide)).trans (fin.more (by decide)),by rw [fin.num _ (by decide),val],ans⟩
  have zero := (postNonneg g.report.final l i).antisymm (le_of_not_gt pos)
  refine ⟨v,Walk.ifNo (test.not.mpr pos),.refl _,?_,?_⟩
  · simp only [cur,touchNext,pos,false_and,or_false]
  simp [current,throughNext,rowAmount,amountAt,← zero]

end FixedPoint.Online.Proof.Rational
