import Machine.FnBook

noncomputable section
namespace FixedPoint.Online.Proof.Rational
open Bits Cells Selection RatGame
variable {S : Type} {p : Env S} {a v u : Point S} {m n i j k w : ℕ}
  {b : Tariff.Size} {D : Band b} {x y r₀ : ℝ}

open Design
variable [NeZero p.x.d] {P : Problem (Fin p.x.d)} {level : ℕ}
  {z : Bank (Design.scale (rounded P p.x.snap)) (n+1)}

open Games Dialog

set_option maxHeartbeats 2000000 in
theorem beginGame (size : Games.Fits p P level) (hp : (p.x.p:ℝ) = P.p) (he : (p.x.eps:ℝ) = P.ε)
    (hn : n+1 ≤ (rounded P p.x.snap).rounds) (rd : Game.Ready z)
    (full : Full p P level n z a) : Start (p:=p) (P:=P) (w:=z.view) (B:=gameBoard p P level)
      (Book p P level z) a := by
  have h := budgetFrom size hp he
  have wide := gameSize (p:=p) P level
  have plan : Plan p (rounded P p.x.snap) (boardWidth p P level) z.view a :=
    ⟨h,full.1.1.constants,narrow h wide rd,measured hn rd wide,full.1.2⟩
  obtain ⟨v,run,f⟩ := plan.run
  have start : Opened p P level z v := ⟨fullCopy full f.same (by decide),fun l d t =>
    let e := f.faces l d t (beforeFinish _ l d t)
    ⟨e.lo,e.hi⟩⟩
  have change : Same v (v.set "numOuter" 0) ["numOuter"] := (Same.refl _).set (by decide) _
  have empty : Book p P level z [] (v.set "numOuter" 0) :=
    ⟨start.copy change (by decide),by change (0:ℚ) = ↑(0:ℕ);simp,fun i => Fin.elim0 i⟩
  exact ⟨v,_,run,opening h rd f,f.wireOut plan.constants,empty,start.full.1.1.constants.lim⟩

theorem partitionDone (size : Games.Fits p P level)
    (hp : (p.x.p:ℝ) = P.p) (he : (p.x.eps:ℝ) = P.ε)
    (hn : n+1 ≤ (rounded P p.x.snap).rounds) (rd : Game.Ready z)
    (ax : Axes p P level (n+1) z a) :
    ∃ u v, Runs p Finite.partitions
        (a.set "epoch" ((rounded P p.x.snap).rounds-(n+1):ℕ)) u ∧
      Runs p Finite.coarseFeatures u v ∧ Start (p:=p) (P:=P) (w:=z.view) (B:=gameBoard p P level)
      (Book p P level z) v := by
  obtain ⟨u,r,c⟩ := partitions size hp he hn rd ax
  obtain ⟨v,t,f⟩ := coarseFeatures size hp he hn rd c
  exact ⟨u,v,r,t,beginGame size hp he hn rd f⟩

end FixedPoint.Online.Proof.Rational
