import Machine.FnReport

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

def pickedMass (name : String) := ans (1+r "a")*eq (Finite.label (r "a")) (r name)
def selMass := Finite.selected (r "a")
def selFee := selMass * Finite.offset (r "a")
def totalCmd := block [inc "prob" selMass,inc "worst" selFee]
def totalNames := ["a","worst","prob"]
def startTotals := [set "prob" 0,set "worst" 0,times "a" (r "numOuter") totalCmd]

variable (g : Report p P level z ms r₀' c₀ a)
include g
theorem Report.selected {name : String} {i : Fin ms.length}
    (ax : num a "a" = i.val) (key : num a name = hypNum l) :
    (val a.mem (pickedMass name):ℝ) = massAt ms r₀' l i := by
  change ((part a.mem.reply ⌊(1:ℚ)+num a "a"⌋₊ *
    (if cell a "1/label" ⌊num a "a"⌋₊ 0 = num a name then (1:ℚ) else 0):ℚ):ℝ) = _
  have h : ⌊(1:ℚ)+num a "a"⌋₊ = 1+i.val := by rw [ax,add_comm,← Nat.cast_succ,Nat.floor_natCast,add_comm]
  rw [g.reply,h,ax,key,Nat.floor_natCast,(g.book.rows i).label,massAt]
  by_cases e : l=(ms.get i).label
  · rw [if_pos e];subst l;rw [if_pos rfl,mul_one]
  rw [if_neg (fun eq => e (hypInject (Nat.cast_injective (R:=ℚ) eq.symm))),mul_zero,
    Rat.cast_zero,if_neg e]

theorem Report.offset {i : Fin ms.length} (ax : num a "a" = i.val) :
    (val a.mem (Finite.offset (r "a")):ℝ) = rowFee ms i := by
  change (cell a "1/intercept" ⌊num a "a"⌋₊ 0:ℝ) = _
  rw [ax,Nat.floor_natCast];exact (g.book.rows i).offset

theorem Report.worstWidth (h : Budget p (rounded P p.x.snap) (boardWidth p P level))
    (l : Hyp (Fin p.x.d)) (i : View.Coord (scale (rounded P p.x.snap))) :
    Short (64*(boardWidth p P level).W 15) (worstTerm ms r₀' l i) := by
  let B := boardWidth p P level
  obtain ⟨lo,hi⟩ := (openingSize h (gameSize (p:=p) P level) g.ready).2 (l,i)
  have w := B.mono (by decide : 2 ≤ 15)
  exact (shortMax ((g.axisWidth l i).mul (lo.up w))
    ((g.axisWidth l i).mul (hi.up w))).up (by unfold B;omega)

theorem Report.totalWidth (h : Budget p (rounded P p.x.snap) (boardWidth p P level))
    (l : Hyp (Fin p.x.d)) (n : ℕ) :
    let X := rounded P p.x.snap
    Short ((boardWidth p P level).W 16) (initialPay ms r₀' l +
      partialSum (coord X) (worstTerm ms r₀' l) n) :=
  seriesSize (l:=15) _ (linearRoom (rounded P p.x.snap)) (g.initWidth l) (g.worstWidth h l) _

theorem Report.fullWidth (h : Budget p (rounded P p.x.snap) (boardWidth p P level))
    (l : Hyp (Fin p.x.d)) :
    Short ((boardWidth p P level).W 16) (worstPay ms r₀' l) := by
  have z := g.totalWidth h l (linear (rounded P p.x.snap))
  dsimp only at z
  rw [partialLast (coordLt _)] at z;exact z

end FixedPoint.Online.Proof.Rational
