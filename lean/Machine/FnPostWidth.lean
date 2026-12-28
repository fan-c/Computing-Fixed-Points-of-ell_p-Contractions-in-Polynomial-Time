import Machine.FnGroupResult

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

def contribution (ms : List (boxGame p P level z).M) (r : List ℚ) (l : Hyp (Fin p.x.d))
    (i : Fin ms.length) := post ms r l i * rowFee ms i

def normalizer (ms : List (boxGame p P level z).M) (r : List ℚ) (l : Hyp (Fin p.x.d)) (i : ℕ) :=
  (rounded P p.x.snap).μ/2 + partialSum Fin.val (contribution ms r l) i

theorem normalizerEq (g : Final (boxGame p P level z) ms r₀' c₀) (pick : Pick.Minimum c₀ l) :
    normalizer ms r₀' l ms.length = (Pick.ticket c₀ l pick).ν := by
  let X := rounded P p.x.snap
  have h := postLaw g pick (fun _ t => 8*FixedPoint.D t.c (z.view.mean (scale X)))
  dsimp only at h
  rw [Law.scale] at h
  rw [normalizer,partialLast (fun i => i.isLt)]
  exact congrArg (X.μ/2 + ·) h.symm

theorem muSmall (h : Budget p (rounded P p.x.snap) (boardWidth p P level)) :
    Short ((boardWidth p P level).W 16) ((rounded P p.x.snap).μ/2) :=
  (shortDiv h.margin (litTwo _)).up ((boardWidth p P level).mono (by decide))

variable (g : Report p P level z ms r₀' c₀ a)
include g
theorem Report.postWidth (l : Hyp (Fin p.x.d)) (i : Fin ms.length) :
    Short ((boardWidth p P level).W 16) (post ms r₀' l i) :=
  shortDiv ((g.prob l i).up ((boardWidth p P level).mono (by decide))) (g.probWidth l)

theorem Report.normWidth (h : Budget p (rounded P p.x.snap) (boardWidth p P level))
    (l : Hyp (Fin p.x.d)) (i : ℕ) :
    Short ((boardWidth p P level).W 17) (normalizer ms r₀' l i) := by
  refine seriesSize _ g.card (muSmall h) (f:=contribution ms r₀' l) (fun i => ?_) _
  have e := (g.fee i).up ((boardWidth p P level).mono (by decide : 13 ≤ 16))
  exact ((g.postWidth l i).mul e).up (by omega)

omit g
def postExpr := pickedMass "winner"/r "den"
def postCmd := block [put "posterior" (r "a") postExpr,
  inc "nu" (Finite.posterior (r "a")*Finite.offset (r "a"))]
def postKeys := ["1/posterior","a","nu"]

structure Normalizing (p : Env S) [NeZero p.x.d] (P : Problem (Fin p.x.d)) (level : ℕ)
    (z : Bank (Design.scale (rounded P p.x.snap)) (n+1))
    (ms : List (boxGame p P level z).M) (r : List ℚ) (l : Hyp (Fin p.x.d))
    (a : Point S) (i : ℕ) (v : Point S) : Prop where
  same : Same a v postKeys
  nu : (num v "nu":ℝ) = normalizer ms r l i
  rows : ∀ j : Fin ms.length, j.val < i → (cell v "1/posterior" j.val 0:ℝ) = post ms r l j

end FixedPoint.Online.Proof.Rational
