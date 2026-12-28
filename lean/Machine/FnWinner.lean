import Machine.FnCornerLoop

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

def ratioPay := r "worst"/r "prob"
def hasMass := lt 0 (r "prob")
def improveGroup := either (eq (r "haveWinner") 0) (lt ratioPay (r "best"))
def saveGroup := block [set "winner" (r "u"),set "den" (r "prob"),
  set "best" ratioPay,set "haveWinner" 1]
def compareGroup := onlyIf improveGroup saveGroup
def checkGroup := block [cornersCmd,compareGroup]
def groupStep := block (startTotals++[onlyIf hasMass checkGroup])
def startSearch := times "u" (r "hyps") groupStep
def searchScratch := ["u","a","worst","prob","aggregate","j","c","f"]
def searchNames := ["winner","den","best","haveWinner"]++searchScratch

structure Winning (c : (boxGame p P level z).Cert) (l : Hyp (Fin p.x.d)) (v : Point S) : Prop where
  flag : num v "haveWinner" = 1
  idx : num v "winner" = hypNum l
  den : (num v "den":ℝ) = (Pick.labels c).w l
  score : (num v "best":ℝ) = Pick.cost c l
  pos : 0 < (Pick.labels c).w l

def Leader (c : (boxGame p P level z).Cert) (i : ℕ) (v : Point S) :=
  (num v "haveWinner" = 0 ∧ ∀ l, hypNum l < i → ¬ 0 < (Pick.labels c).w l) ∨
  ∃ l, Winning c l v ∧ ∀ j, hypNum j < i → 0 < (Pick.labels c).w j → Pick.cost c l ≤ Pick.cost c j

theorem Leader.copy (g : Leader c₀ i a) (f : Same a v searchScratch) : Leader c₀ i v := by
  rcases g with ⟨flag,none⟩|⟨l,s,best⟩
  · exact .inl ⟨(f.num _ (by decide)).trans flag,none⟩
  exact .inr ⟨l,⟨(f.num _ (by decide)).trans s.flag,(f.num _ (by decide)).trans s.idx,
    (congrArg Rat.cast (f.num _ (by decide))).trans s.den,
    (congrArg Rat.cast (f.num _ (by decide))).trans s.score,s.pos⟩,best⟩

theorem Leader.skip (g : Leader c₀ (hypNum l) a) (bad : ¬ 0 < (Pick.labels c₀).w l) :
    Leader c₀ (hypNum l+1) a := by
  rcases g with ⟨flag,none⟩|⟨k,s,best⟩
  · refine .inl ⟨flag,fun j lt => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp lt with e|e
    · exact none j e
    rw [hypInject e];exact bad
  refine .inr ⟨k,s,fun j lt pos => ?_⟩
  rcases Nat.lt_succ_iff_lt_or_eq.mp lt with e|e
  · exact best j e pos
  rw [hypInject e] at pos;contradiction

theorem winnerWrite (h : Budget p (rounded P p.x.snap) (boardWidth p P level))
    (g : Report p P level z ms r₀' c₀ a) (lab : num a "u" = hypNum l)
    (prob : (num a "prob":ℝ) = groupMass ms r₀' l) (cost : (num a "worst":ℝ) = worstPay ms r₀' l)
    (pos : 0 < (Pick.labels c₀).w l) :
    (val a.mem ratioPay:ℝ) = Pick.cost c₀ l ∧
    ∃ v, Runs p saveGroup a v ∧ Same a v searchNames ∧ Winning c₀ l v := by
  let X := rounded P p.x.snap
  let B := boardWidth p P level
  have limit := (hypBound l).le.trans ((sideCount X).trans h.digit)
  have ratio : (val a.mem ratioPay:ℝ) = worstPay ms r₀' l/groupMass ms r₀' l := by
    change ((num a "worst"/num a "prob":ℚ):ℝ) = _
    rw [Rat.cast_div,prob,cost]
  have eq := ratio.trans (by rw [worstIdentity g.final,probIdentity g.final,mul_div_cancel_left₀ _ pos.ne'])
  have ww := shortDiv (g.fullWidth h l) ((g.probWidth l).up (B.mono (by decide : 15 ≤ 16)))
  let b := a.set "winner" (hypNum l)
  let u := b.set "den" (num a "prob")
  let v := (u.set "best" (val a.mem ratioPay)).set "haveWinner" 1
  have run : Runs p saveGroup a v :=
    Runs.cons (.set lab (fit_nat limit)) (Runs.cons (.set rfl (store (h.cap (by decide))
      (g.probWidth l) prob)) (Runs.cons (.set rfl (store (h.cap (by decide)) ww ratio))
        (Runs.cons (.set rfl (fit_one _)) .skip)))
  exact ⟨eq,v,run,((((Same.refl _).set (by decide) _).set (by decide) _).set (by decide) _).set
    (by decide) _,rfl,rfl,prob.trans (probIdentity g.final l),eq,pos⟩

end FixedPoint.Online.Proof.Rational
