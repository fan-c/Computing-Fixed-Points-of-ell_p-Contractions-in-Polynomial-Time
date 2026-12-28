import Machine.FnSlopeChange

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

set_option maxHeartbeats 2100000 in
theorem addStep (h : Budget p (rounded P p.x.snap) (boardWidth p P level))
    (g : Adding p P level z ms q k₁ wit a l (keyPos (scale (rounded P p.x.snap)).shape u₀) v) :
    let i := keyPos (scale (rounded P p.x.snap)).shape u₀
    ∃ y, Runs p addCmd (v.set "f" i) y ∧ Adding p P level z ms q k₁ wit a l (i+1) y := by
  intro i
  let X := rounded P p.x.snap
  let idx := addAt (p:=p) X z.view k₁ l u₀
  let b := v.set "f" i
  let w := b.set "loc" (coord X idx)
  have fb : Same v b ["f","loc"] := (Same.refl _).set (by decide) _
  have fw : Same v w ["f","loc"] := fb.set (by decide) _
  have pos : val b.mem locExpr = coord X idx :=
    flattenAt (d:=r "j") (c:=r "c") (f:=r "f") (j:=l.1) (i:=u₀) (m:=idx.2.1)
      (g.pair.copy fb (by decide)).base.const g.axis g.tag rfl
  have limit : coord X idx ≤ p.W := (coordLt X idx).le.trans ((linearRoom X).trans h.digit)
  let y := w.write ⟨"2/slope",ms.length,coord X idx,0⟩ (val w.mem addExpr)
  have outer : ⌊val w.mem (r "outer")⌋₊ = ms.length := by
    rw [reg,fw.num _ (by decide),g.pair.base.outer,Nat.floor_natCast]
  have addr : ⌊val w.mem (r "loc")⌋₊ = coord X idx := Nat.floor_natCast _
  have go : Runs p addCmd b y :=
    Runs.cons (.set pos (fit_nat limit)) (Runs.cons
      (.put outer addr rfl rfl (store (h.cap (by decide)) (g.pair.slopeSize idx (hypNum l+1))
        (atSlot g))) .skip)
  refine ⟨y,go,((g.pair.copy fw (by decide)).write (by decide) _ _),g.state,
    g.error,g.axis,g.edge,g.tag,g.coeff,?_⟩
  intro c
  rw [cutNext c wit l u₀]
  unfold tableEntry y
  rw [afterWrite]
  by_cases e : coord X c = coord X idx
  · have eq := coordUnique X e
    subst c
    rw [if_pos ⟨rfl,rfl,rfl⟩,if_pos rfl];exact atSlot g
  rw [if_neg (fun h => e h.2.2),if_neg e]
  exact g.slots c

theorem addSlope (h : Budget p (rounded P p.x.snap) (boardWidth p P level))
    (g : Adding p P level z ms q k₁ wit a l 0 v) :
    ∃ y, Runs p scanSlope v y ∧ num y "j" = l.1.val ∧ Slopes p P level z ms q k₁ wit a (hypNum l+1) y := by
  let X := rounded P p.x.snap
  have cnt : ⌊val v.mem (r "S")⌋₊ = dim (scale X).shape := by
    rw [reg,g.pair.base.const.basis,Nat.floor_natCast,dimEq];rfl
  have fuel : dim (scale X).shape ≤ p.K := by rw [dimEq];exact (Tariff.Finite.fits X).basis.trans h.fuel
  let R := Adding p P level z ms q k₁ wit a l
  have step := visitKey (scale X).shape
    (P:=fun i => ∀ u, R i u → ∃ y, Runs p addCmd (u.set "f" i) y ∧ R (i+1) y)
    (fun k _ g => addStep (u₀:=k) h g)
  obtain ⟨y,rn,f⟩ := iterate (s:="f") (R:=R) cnt fuel g step
  exact ⟨y,rn,f.axis,f.finish⟩

end FixedPoint.Online.Proof.Rational
