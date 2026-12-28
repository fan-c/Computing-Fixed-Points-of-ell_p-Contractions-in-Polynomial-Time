import Machine.FnQueryBuild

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

def locateKeys := ["inner","1/point","2/lambda"] ++ trialKeys

variable (g : Located p P level z ms q k₁ ts x₁ a)
include g
theorem Located.copy {names : List String} (f : Same a v names)
    (ok : ∀ s ∈ locateKeys, s ∉ names) : Located p P level z ms q k₁ ts x₁ v :=
  ⟨g.trials.copy f (fun s e => ok s (List.mem_append_right _ e)),g.count,
    (f.num _ (ok _ (by decide))).trans g.index,fun d =>
    (g.site d).copy (f.cell _ (ok _ (by decide)) _ _) (fun _ => f.cell _ (ok _ (by decide)) _ _)⟩

theorem Located.heap (eq : a.mem.heap = v.mem.heap) : Located p P level z ms q k₁ ts x₁ v := by
  have f (s i j) : cell v s i j = cell a s i j := by unfold Cells.cell;rw [eq]
  exact ⟨trialsLocal g.trials eq,g.count,(f _ _ _).trans g.index,fun d =>
    (g.site d).copy (f _ _ _) (fun _ => f _ _ _)⟩

theorem Located.const : Constants p (rounded P p.x.snap) a := g.trials.base.const

theorem Located.onPoint {y : List ℚ} (hy : y.length = p.x.d)
    (eq : vector p.x.d y = point (scale (rounded P p.x.snap)) z.view k₁ x₁) :
    Source.finite.on a.mem y := by
  intro i lt
  rw [hy] at lt
  let d : Fin p.x.d := ⟨i,lt⟩
  apply Rat.cast_injective (α:=ℝ)
  exact (g.site d).point.trans (congrFun eq.symm d)

omit g
def Gval (X : Data (Fin p.x.d)) {b : FixedPoint.State (Fin p.x.d)} (w : View b)
    (k : Fin p.x.d → Fin (scale X).N) (x : Inner.Key (scale X).shape → ℝ) :=
  X.residual (point (scale X) w k x)

def loss (X : Data (Fin p.x.d)) {b : FixedPoint.State (Fin p.x.d)} (w : View b)
    (k : Fin p.x.d → Fin (scale X).N) (x : Inner.Key (scale X).shape → ℝ) (j : Fin p.x.d) :=
  X.score |Gval (p:=p) X w k x j|

include g
theorem Located.residualWidth (h : Budget p (rounded P p.x.snap) (boardWidth p P level))
    (d : Fin p.x.d) :
    Short ((boardWidth p P level).W 9) (Gval (p:=p) (rounded P p.x.snap) z.view k₁ x₁ d) := by
  let X := rounded P p.x.snap
  let B := boardWidth p P level
  let x := Games.point (scale X) z.view k₁ x₁
  have unit : InCube x := Games.cube z.view k₁ x₁
  have grid : Short X.bits (X.O x d) := Bits.dyadic (X.cube x unit d) (grid_value P p.x.snap unit d)
  have fit : X.bits ≤ B.W 8 := (Nat.le_of_succ_le (Tariff.Finite.fits X).bits).trans (B.base _)
  have num := (Bits.one.sub (h.gamma.up (B.mono (by decide : 2 ≤ 8)))).mul (grid.up fit)
  exact (num.sub (g.site d).narrow).up (le_trans (by unfold B;omega) (enlarge B 8))

theorem Located.lossWidth (h : Budget p (rounded P p.x.snap) (boardWidth p P level))
    (d : Fin p.x.d) :
    Short ((boardWidth p P level).W 16) (loss (p:=p) (rounded P p.x.snap) z.view k₁ x₁ d) := by
  have w := absWidth (g.residualWidth h d)
  have pow := pwWidth h w (by decide)
  exact shortMul (l:=15) (w.up ((boardWidth p P level).mono (by decide))) pow

omit g
def scoreNames := ["j","1/G","abs","score"] ++ powerKeys
def residualExpr := (1-r "gamma")*ans (r "j")-readPoint
def scoreCmd := block [
  put "G" (r "j") residualExpr,set "abs" (mag (at₁ "G" (r "j"))),
  Finite.power (r "abs"),inc "score" (r "abs"*r "pw")]

end FixedPoint.Online.Proof.Rational
