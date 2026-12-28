import Machine.FnGradient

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

def costArg := coefExpr*Finite.readout (r "u") (r "j") (Finite.key (r "outer") (r "j")+r "side")
def costCmd := [set "cost" 0,runSides (inc "cost" costArg)]
def costNames := ["cost","side","j"]

theorem costRead (g : Paired p P level z ms q k₁ wit a)
    (lab : num a "u" = hypNum l) (ax : num a "j" = h₀.1.val)
    (s : num a "side" = sidePos h₀.2) :
    (val a.mem costArg:ℝ) = costPart wit q l h₀ := by
  change ((val a.mem coefExpr * cube a "3/readout" ⌊num a "u"⌋₊ ⌊num a "j"⌋₊
    ⌊val a.mem (Finite.key (r "outer") (r "j")+r "side")⌋₊:ℚ):ℝ) = _
  rw [g.readKey _ _ ax s,lab,ax,Nat.floor_natCast,Nat.floor_natCast,Nat.floor_natCast,
    Rat.cast_mul]
  exact congrArg₂ (· * ·) (g.readCoef _ _ ax s) (g.base.raw _ _ _)

theorem costRun (h : Budget p (rounded P p.x.snap) (boardWidth p P level))
    (g : Paired p P level z ms q k₁ wit a) (lab : num a "u" = hypNum l) :
    ∃ v, Front p costCmd a v ∧ Same a v costNames ∧
      (num v "cost":ℝ) = pairing wit.c (z.view.table (scale (rounded P p.x.snap)) q l) := by
  let X := rounded P p.x.snap
  let R (i : ℕ) (v : Point S) := Same a v costNames ∧ (num v "cost":ℝ) = tally (costPart wit q l) i
  let b := a.set "cost" 0
  have init : R 0 b := ⟨(Same.refl _).set (by decide) _,by rw [tallyFirst];exact Rat.cast_zero⟩
  have two : 2 ≤ p.K := (le_trans (by decide : 2 ≤ 1024) (Tariff.Finite.capacity X).ample).trans h.fuel
  have step (j : Hyp (Fin p.x.d)) (u) (f : R (hypNum j) u)
      (d : num u "j" = j.1.val) (s : num u "side" = sidePos j.2) :
      ∃ v, Runs p (inc "cost" costArg) u v ∧ num v "j" = j.1.val ∧ R (hypNum j+1) v := by
    have e := costRead (l:=l) (h₀:=j) (g.copy f.1 (by decide))
      ((f.1.num _ (by decide)).trans lab) d s
    have y : (val u.mem (r "cost"+costArg):ℝ) = tally (costPart wit q l) (hypNum j+1) := by
      change ((num u "cost"+val u.mem costArg:ℚ):ℝ) = _
      rw [Rat.cast_add,f.2,e,tallyNext]
    exact ⟨_,setReal (s:="cost") (g.costSize l _) (h.cap (by decide)) y,d,f.1.set (by decide) _,y⟩
  obtain ⟨v,go,c,eq⟩ := eachSide (R:=R) (dimension (g.copy init.1 (by decide)).base.const)
    (axisRoom h) two init (fun _ _ f _ => ⟨f.1.set (by decide) _,f.2⟩)
    (fun _ _ f _ => ⟨f.1.set (by decide) _,f.2⟩) step
  exact ⟨v,.cons (.set rfl (fit_zero _)) (.cons go .nil),c,eq.trans (costEq wit q l)⟩

end FixedPoint.Online.Proof.Rational
