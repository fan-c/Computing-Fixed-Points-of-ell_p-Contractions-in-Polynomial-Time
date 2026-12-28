import Machine.FnGroupChoice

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

/-- Keep the proved epoch size invariant across game calls. This allows
the selection arithmetic to use both original box widths. -/
def Journal (p : Env S) [NeZero p.x.d] (P : Problem (Fin p.x.d)) (level : ℕ)
    (z : Bank (Design.scale (rounded P p.x.snap)) (n+1))
    (ms : List (boxGame p P level z).M) (a : Point S) :=
  Book p P level z ms a ∧ Game.Ready z

theorem startJournal (size : Games.Fits p P level)
    (hp : (p.x.p:ℝ) = P.p) (he : (p.x.eps:ℝ) = P.ε)
    (hn : n+1 ≤ (rounded P p.x.snap).rounds) (rd : Game.Ready z)
    (ax : Axes p P level (n+1) z a) :
    ∃ u v, Runs p Finite.partitions
        (a.set "epoch" ((rounded P p.x.snap).rounds-(n+1):ℕ)) u ∧
      Runs p Finite.coarseFeatures u v ∧ Start (p:=p) (P:=P) (w:=z.view) (B:=gameBoard p P level)
      (Journal p P level z) v := by
  obtain ⟨u,v,r₁,r₂,op⟩ := partitionDone size hp he hn rd ax
  obtain ⟨b,l,run,msg,f,g,h⟩ := op.header
  exact ⟨u,v,r₁,r₂,⟨b,l,run,msg,f,⟨g,rd⟩,h⟩⟩

def journalRows (size : Games.Fits p P level)
    (h : Budget p (rounded P p.x.snap) (boardWidth p P level))
    (hn : n+1 ≤ (rounded P p.x.snap).rounds) (rd : Game.Ready z) :
    OuterWork (p:=p) (P:=P) (w:=z.view) (B:=gameBoard p P level) (Journal p P level z) := by
  let g := outerWork size h hn rd
  refine ⟨g.tableAt,g.combined,g.picked,g.pair,?_,?_,g.signs,g.scan,g.detail,?_⟩
  · exact fun data e => ⟨g.frame data.1 e,data.2⟩
  · exact fun _ _ _ data => g.data _ _ _ data.1
  intro ms q k y a data
  obtain ⟨l,v,msg,sel,run,same,next,out⟩ := g.emit ms q k y a data
  exact ⟨l,v,msg,sel,run,same,⟨next,rd⟩,out⟩

theorem journalChoice (h : Budget p (rounded P p.x.snap) (boardWidth p P level))
    (g : Journal p P level z ms a)
    (f : Final (boxGame p P level z) ms a.mem.reply c₀) :
    Choice (p:=p) (P:=P) z.view c₀ a (AfterChoice p P level z) :=
  selectGroup h g.2 g.1 f

end FixedPoint.Online.Proof.Rational
