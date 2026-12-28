import Machine.FnFinalSum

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

def mixTerm (a : Point S) (d : ℕ) (s : Bool) (i : ℕ) :=
  (part a.mem.reply (1+i):ℝ)*clampZero s (cell a "2/face" i d)

variable (g : Trials p P level z ms q k₁ ts a)
  (f : Final (innerBox p P level z k₁) ts a.mem.reply cert)
include g f
set_option maxHeartbeats 1600000 in
theorem coefficient (d : Fin p.x.d) (s : Bool) :
    (boundary z.view (gameBoard p P level) k₁ cert).c d (adjEdge (k₁ d) s) =
      ∑ i : Fin ts.length, mixTerm a d.val s i.val := by
  let X := rounded P p.x.snap
  let G := innerBox p P level z k₁
  let I := View.cube (scale X) k₁
  let v := z.view.v (scale X)
  let e := adjEdge (k₁ d) s
  let r := fun m : G.M => I.edge v m.x m.g d e
  change (Scalar.certificate I v cert.μ (fun i => (cert.ms i).x)
    (fun i => (cert.ms i).g)).val d e = _
  rw [Scalar.certificate_eq]
  change cert.μ.avg (fun i => r (cert.ms i)) = _
  rw [paidRows f r]
  apply Finset.sum_congr rfl
  intro i _
  unfold mixTerm
  rw [(g.rows i d).1]
  have bound := z.view.proper (scale X) k₁ d
  unfold normalPart
  erw [separated bound]
  have ne := adjDistinct (k₁ d)
  cases s <;> simp only [r,Cell.edge,weightOne,I,View.cube,v,e,adjEdge,Bool.false_eq_true,
    if_false,if_true,ne,ne.symm,add_zero,zero_add]

theorem mixTermWidth (d : Fin p.x.d) (s : Bool) (i : Fin ts.length) :
    Short (64*(boardWidth p P level).W 11) (mixTerm a d.val s i.val) := by
  have h : Short ((boardWidth p P level).W 11) (part a.mem.reply (1+i.val)) := by
    rw [f.enc];exact f.short _
  have k := (clampShort s (g.rows i d).2).up ((boardWidth p P level).mono (by decide : 10 ≤ 11))
  exact (h.mul k).up (by omega)

theorem coefficientWidth (d : Fin p.x.d) (s : Bool) :
    Short ((boardWidth p P level).W 12)
      ((boundary z.view (gameBoard p P level) k₁ cert).c d (adjEdge (k₁ d) s)) := by
  rw [coefficient g f]
  exact seriesZero (l:=11) _ (by rw [Fintype.card_fin];exact f.num.trans (innerBox p P level z k₁).steps)
    (mixTermWidth g f d s)

end FixedPoint.Online.Proof.Rational
