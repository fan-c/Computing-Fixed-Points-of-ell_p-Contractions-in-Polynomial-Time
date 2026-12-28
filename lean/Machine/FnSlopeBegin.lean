import Machine.FnAddSlope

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

def offArg := r "err"+mag (r "co")*Finite.mean (r "j") (r "c")
def coefExpr := Finite.coef (r "outer") (r "j") (r "side")
def edgeStart := [set "e" (Finite.key (r "outer") (r "j")+r "side"),
  set "c" (Finite.tag (r "j") (r "e")),set "co" coefExpr,set "err" offArg]
def slopeAxis := block (edgeStart++[scanSlope])
def edgeNames := ["e","c","co","err"]

set_option maxHeartbeats 2400000 in
theorem edgeStep (h : Budget p (rounded P p.x.snap) (boardWidth p P level))
    (rd : Game.Ready z)
    (g : Slopes p P level z ms q k₁ wit a (hypNum l) v)
    (ax : num v "j" = l.1.val) (side : num v "side" = sidePos l.2) :
    ∃ y, Runs p slopeAxis v y ∧ num y "j" = l.1.val ∧ Slopes p P level z ms q k₁ wit a (hypNum l+1) y := by
  let X := rounded P p.x.snap
  let e := adjEdge (k₁ l.1) l.2
  let t := z.view.tag (scale X) l.1 e
  let b := v.set "e" e.val
  let c := b.set "c" ((scale X).markNumber t)
  let w := c.set "co" (val c.mem coefExpr)
  let u := w.set "err" (val w.mem offArg)
  have fb : Same v b edgeNames := (Same.refl _).set (by decide) _
  have fc : Same v c edgeNames := fb.set (by decide) _
  have fw : Same v w edgeNames := fc.set (by decide) _
  have fu : Same v u edgeNames := fw.set (by decide) _
  have tag := (g.pair.copy fb (by decide)).readTag l.1 e ax rfl
  have coef := (g.pair.copy fc (by decide)).readCoef l.1 l.2 ax side
  have mn := (g.pair.copy fw (by decide)).readMean l.1 e ax rfl
  have eq : (val w.mem offArg:ℝ) = tally (offsetPart wit) (hypNum l+1) := by
    change ((num v "err"+val w.mem (mag (r "co"))*val w.mem (Finite.mean (r "j") (r "c")):ℚ):ℝ) = _
    rw [Rat.cast_add,Rat.cast_mul,g.error,magCast,mn,tallyNext]
    exact congrArg (tally (offsetPart wit) (hypNum l) + ·)
      (congrArg (fun x => |x| * z.view.mean (scale X) l.1 e) coef)
  have fit := Tariff.Finite.fits X
  have size : e.val ≤ p.W := e.isLt.le.trans (fit.edges.trans h.digit)
  have mark : (scale X).markNumber t ≤ p.W := (markPos t).le.trans (fit.marks.trans h.digit)
  have pre : Front p edgeStart v u := .cons
    (.set (g.pair.readKey _ _ ax side) (fit_nat size)) (.cons (.set tag (fit_nat mark))
    (.cons (setReal (s:="co") (g.pair.width l.1 e) (h.cap (by decide)) coef)
    (.cons (setReal (s:="err") (g.pair.offsetSize h rd _).1 (h.cap (by decide)) eq) .nil)))
  have init : Adding p P level z ms q k₁ wit a l 0 u := by
    refine ⟨g.pair.copy fu (by decide),g.state,eq,ax,rfl,rfl,coef,fun j => ?_⟩
    rw [cutValue,if_neg (Nat.not_lt_zero _),add_zero];exact g.slots j
  obtain ⟨y,rn,j,d⟩ := addSlope h init
  exact ⟨y,(pre.append (.cons rn .nil)).blockRun,j,d⟩

end FixedPoint.Online.Proof.Rational
