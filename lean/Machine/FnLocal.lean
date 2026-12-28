import Machine.FnAdvance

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

/-- The five fields of the fixed controller, all constructed locally.
No assumption is made about table contents or completion of a play. -/
def localGame (size : Games.Fits p P level)
    (hp : (p.x.p:ℝ) = P.p) (he : (p.x.eps:ℝ) = P.ε) :
    LocalGame p P level (orders (rounded P p.x.snap)) where
  axes := Axes p P level
  tables := fun _ z => Journal p P level z
  posterior := fun _ z => AfterChoice p P level z
  setup := setup size hp he
  partition := fun _ _ _ hn rd ax => startJournal size hp he hn rd ax
  rows := fun _ _ hn rd => journalRows size (budgetFrom size hp he) hn rd
  select := fun _ _ _ _ _ g f => journalChoice (budgetFrom size hp he) g f
  reward := fun _ _ _ _ hn _ g => reward (budgetFrom size hp he) hn g

end FixedPoint.Online.Proof.Rational
