import Machine.FnWinner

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

theorem comparePositive (h : Budget p (rounded P p.x.snap) (boardWidth p P level))
    (g : Report p P level z ms r₀' c₀ a) (lab : num a "u" = hypNum l)
    (prob : (num a "prob":ℝ) = groupMass ms r₀' l) (cost : (num a "worst":ℝ) = worstPay ms r₀' l)
    (pos : 0 < (Pick.labels c₀).w l) (old : Leader c₀ (hypNum l) a) :
    ∃ v, Runs p compareGroup a v ∧ Same a v searchNames ∧ Leader c₀ (hypNum l+1) v := by
  obtain ⟨eq,v,rn,fr,new⟩ := winnerWrite h g lab prob cost pos
  have test : val a.mem improveGroup = 1 ↔
      num a "haveWinner" = 0 ∨ Pick.cost c₀ l < (num a "best":ℝ) := by
    rw [improveGroup,testOr,testEq,testLt,eq];rfl
  by_cases yes : val a.mem improveGroup = 1
  · refine ⟨v,Walk.ifYes yes rn,fr,.inr ⟨l,new,?_⟩⟩
    intro i lt p₀
    rcases Nat.lt_succ_iff_lt_or_eq.mp lt with e|e
    · rcases old with ⟨_,bad⟩|⟨k,w,best⟩
      · exact (bad i e p₀).elim
      have less := (test.mp yes).resolve_left (by rw [w.flag];decide)
      rw [w.score] at less
      exact less.le.trans (best i e p₀)
    rw [hypInject e]
  obtain ⟨nz,ge⟩ := not_or.mp (test.not.mp yes)
  rcases old with ⟨bad,_⟩|⟨k,w,best⟩
  · contradiction
  refine ⟨a,Walk.ifNo yes,.refl _,.inr ⟨k,w,?_⟩⟩
  intro i lt p₀
  rcases Nat.lt_succ_iff_lt_or_eq.mp lt with e|e
  · exact best i e p₀
  rw [hypInject e,← w.score];exact le_of_not_gt ge

set_option maxHeartbeats 1800000 in
theorem inspectGroup (h : Budget p (rounded P p.x.snap) (boardWidth p P level))
    (g : Report p P level z ms r₀' c₀ a) (lead : Leader c₀ (hypNum l) a) :
    ∃ v, Runs p groupStep (a.set "u" (hypNum l)) v ∧ Report p P level z ms r₀' c₀ v ∧
      Leader c₀ (hypNum l+1) v := by
  let b := a.set "u" (hypNum l)
  have fb : Same a b searchScratch := (Same.refl _).set (by decide) _
  obtain ⟨u,pre,fr,prob,val⟩ := groupRun (l:=l) h (g.copy fb (by decide)) rfl
  have fu := fb.trans (fr.more (by decide))
  have test : Online.val u.mem hasMass = 1 ↔ 0 < (Pick.labels c₀).w l := by
    rw [hasMass,testLt,reg,prob,probIdentity g.final]
    change ((0:ℚ):ℝ) < _ ↔ _;rw [Rat.cast_zero]
  by_cases yes : 0 < (Pick.labels c₀).w l
  · obtain ⟨v,rn,f,price⟩ := cornerRun (l:=l) h (g.copy fu (by decide)) (fr.num _ (by decide)) val
    have fv := fu.trans (f.more (by decide))
    have d := g.copy fv (by decide)
    obtain ⟨w,run,c,done⟩ := comparePositive h d
      ((f.num _ (by decide)).trans (fr.num _ (by decide)))
      ((congrArg Rat.cast (f.num _ (by decide))).trans prob) price yes (lead.copy fv)
    exact ⟨w,(pre.append (.cons (Walk.ifYes (test.mpr yes) (rn.cons (run.cons .skip))) .nil)).blockRun,
      d.copy c (by decide),done⟩
  exact ⟨u,(pre.append (.cons (Walk.ifNo (test.not.mpr yes)) .nil)).blockRun,
    g.copy fu (by decide),(lead.copy fu).skip yes⟩

end FixedPoint.Online.Proof.Rational
