import Machine.FnPushKeys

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

def stops (t : z.view.Ticket (scale (rounded P p.x.snap))) (d : Fin p.x.d)
    (w k : ℕ) (a : Point S) :=
  Between (z.axis d) (t.fixed_push d) w d.val (processed (p:=p) z d k) a

theorem nextStop (h : processed (p:=p) z d (e.val+1) x) :
    let s := scale (rounded P p.x.snap)
    ((processed (p:=p) z d e.val x ∨ x = z.view.v s d e) ∨
      x = (z.view.C s d e).a) ∨ x = (z.view.C s d e).b := by
  intro s
  rcases h with q|⟨f,hf,hit⟩
  · exact .inl (.inl (.inl (.inl q)))
  rcases (Nat.le_of_lt_succ hf).eq_or_lt with eq|lt
  · have : f = e := Fin.ext eq
    subst f
    rcases hit with a|a|a
    · exact .inl (.inl (.inr a))
    · exact .inl (.inr a)
    exact .inr a
  exact .inl (.inl (.inl (.inr ⟨f,lt,hit⟩)))

theorem finishStops (b : stops (p:=p) t d w ((scale (rounded P p.x.snap)).N+1) a)
    (g : Measured (rounded P p.x.snap) (t.fixed_push d) w) :
    SplitReads a d.val (z.axis d) (t.fixed_push d) := by
  obtain ⟨m,c,r,f,done⟩ := b
  exact f.complete g (fun x h => ((pushKeys t d x).mp h).elim (f.old x) (done x)) r

theorem axisDigit (h : Budget p (rounded P p.x.snap) (boardWidth p P level)) (d : Fin p.x.d) :
    d.val ≤ p.W := by
  have lim := (Tariff.Finite.fits (rounded P p.x.snap)).dim.trans h.digit
  rw [Fintype.card_fin] at lim
  exact d.isLt.le.trans lim

def extraCuts := block [
  insertKnot (r "j") (Finite.fine (r "j") (r "e")),
  insertKnot (r "j") (Finite.pointL (r "j") (r "e")),
  insertKnot (r "j") (Finite.pointR (r "j") (r "e"))]

end FixedPoint.Online.Proof.Rational
