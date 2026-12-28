import Machine.FnWorst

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

structure Report (p : Env S) [NeZero p.x.d] (P : Problem (Fin p.x.d)) (level : ℕ)
    (z : Bank (Design.scale (rounded P p.x.snap)) (n+1))
    (ms : List (boxGame p P level z).M) (r : List ℚ)
    (c : (boxGame p P level z).Cert) (a : Point S) : Prop where
  ready : Game.Ready z
  book : Book p P level z ms a
  reply : a.mem.reply = r
  final : Final (boxGame p P level z) ms r c

def rowFee (ms : List (boxGame p P level z).M) (i : Fin ms.length) :=
  (boxGame p P level z).U.c (ms.get i)
def rowSlope (ms : List (boxGame p P level z).M) (c : View.Coord (scale (rounded P p.x.snap)))
    (i : Fin ms.length) := z.view.axisSlope (scale (rounded P p.x.snap)) (ms.get i) c

variable (g : Report p P level z ms r₀' c₀ a)
include g
theorem Report.copy {names : List String} (f : Same a v names) (ok : ∀ s ∈ bookKeys, s ∉ names) :
    Report p P level z ms r₀' c₀ v := ⟨g.ready,bookCopy g.book f ok,f.reply.trans g.reply,g.final⟩
theorem Report.const : Constants p (rounded P p.x.snap) a := g.book.base.full.1.1.constants
theorem Report.size : ms.length ≤ (Tariff.Finite.capacity (rounded P p.x.snap)).H :=
  g.final.num.trans (boxGame p P level z).steps
theorem Report.card : Fintype.card (Fin ms.length) ≤ (Tariff.Finite.capacity (rounded P p.x.snap)).H := by
  rw [Fintype.card_fin];exact g.size

theorem Report.prob (l : Hyp (Fin p.x.d)) (i : Fin ms.length) :
    Short ((boardWidth p P level).W 14) (massAt ms r₀' l i) := by
  unfold massAt
  split
  · rw [g.final.enc];exact g.final.short _
  exact Bits.zero.up (Nat.zero_le _)

theorem Report.fee (i : Fin ms.length) :
    Short ((boardWidth p P level).W 13) (rowFee ms i) := (g.book.rows i).offsetWidth

theorem Report.feeTerm (l : Hyp (Fin p.x.d)) (i : Fin ms.length) :
    Short (64*(boardWidth p P level).W 14) (massAt ms r₀' l i*rowFee ms i) :=
  ((g.prob l i).mul ((g.fee i).up ((boardWidth p P level).mono (by decide : 13 ≤ 14)))).up (by omega)

theorem Report.slopeTerm (l : Hyp (Fin p.x.d)) (i₀ : View.Coord (scale (rounded P p.x.snap)))
    (i : Fin ms.length) :
    Short (64*(boardWidth p P level).W 14) (massAt ms r₀' l i*rowSlope ms i₀ i) := by
  have h := ((g.book.rows i).slopeWidth i₀).up ((boardWidth p P level).mono (by decide : 13 ≤ 14))
  exact ((g.prob l i).mul h).up (by omega)

theorem Report.probWidth (l : Hyp (Fin p.x.d)) :
    Short ((boardWidth p P level).W 15) (groupMass ms r₀' l) :=
  seriesZero (l:=14) _ g.card (fun i => (g.prob l i).up (by omega))
theorem Report.initWidth (l : Hyp (Fin p.x.d)) :
    Short ((boardWidth p P level).W 15) (initialPay ms r₀' l) := seriesZero (l:=14) _ g.card (g.feeTerm l)
theorem Report.axisWidth (l : Hyp (Fin p.x.d)) (i₀ : View.Coord (scale (rounded P p.x.snap))) :
    Short ((boardWidth p P level).W 15) (axisPay ms r₀' l i₀) :=
  seriesZero (l:=14) _ g.card (g.slopeTerm l i₀)

end FixedPoint.Online.Proof.Rational
