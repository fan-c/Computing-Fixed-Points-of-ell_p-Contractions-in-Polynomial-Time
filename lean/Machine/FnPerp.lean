import Machine.FnFaceInput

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

def perpCmd := [set "perp" 0,set "g" (at₁ "G" (r "j")),gate false,gate true]
def projNames := ["perp","g"]
def perpSave := put₂ "face" (r "inner") (r "j") (r "perp")

set_option maxHeartbeats 1800000 in
theorem FaceInput.project (g : FaceInput p P level z ms q k₁ x₁ d m a)
    (axis : num a "j" = d.val) (h : Budget p (rounded P p.x.snap) (boardWidth p P level)) :
    ∃ v, Front p perpCmd a v ∧ Same a v projNames ∧
      (num v "g":ℝ) = Gval (p:=p) (rounded P p.x.snap) z.view k₁ x₁ d ∧
      (num v "perp":ℝ) = normalVal (p:=p) (rounded P p.x.snap) z.view k₁ x₁ d := by
  let b := a.set "perp" 0
  let e := at₁ "G" (r "j")
  let v := b.set "g" (val b.mem e)
  have read : (val b.mem e:ℝ) = Gval (p:=p) (rounded P p.x.snap) z.view k₁ x₁ d := by
    change (cell a "1/G" ⌊num a "j"⌋₊ 0:ℝ) = _
    rw [axis,Nat.floor_natCast,g.stored]
  have fv : Same a v projNames := ((Same.refl _).set (by decide) _).set (by decide) _
  have data := g.copy fv (by decide)
  have ax := (fv.num "j" (by decide)).trans axis
  have vg : (num v "g":ℝ) = Gval (p:=p) (rounded P p.x.snap) z.view k₁ x₁ d := read
  obtain ⟨u,r₁,f₁,y₁⟩ := onFace false g.small (h.cap (by decide)) vg (data.read ax) (data.edge ax false)
  have uf : Same a u projNames := fv.trans (f₁.more (by decide))
  have new := g.copy uf (by decide)
  have aj := (uf.num "j" (by decide)).trans axis
  have ug := (congrArg (Rat.cast (K:=ℝ)) (f₁.num "g" (by decide))).trans vg
  obtain ⟨y,r₂,f₂,y₂⟩ := onFace true g.small (h.cap (by decide)) ug (new.read aj) (new.edge aj true)
  refine ⟨y,.cons (.set rfl (fit_zero _)) (.cons (setReal (s:="g") g.small (h.cap (by decide)) read)
    (.cons r₁ (.cons r₂ .nil))),uf.trans (f₂.more (by decide)),
    (congrArg Rat.cast (f₂.num "g" (by decide))).trans ug,?_⟩
  rw [y₂,y₁,show num v "perp" = 0 from rfl,Rat.cast_zero]
  exact twoFaces (z.view.proper (scale (rounded P p.x.snap)) k₁ d)

end FixedPoint.Online.Proof.Rational
