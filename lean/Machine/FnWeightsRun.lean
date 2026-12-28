import Machine.FnSpinWeights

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

structure Mixture (p : Env S) [NeZero p.x.d] (P : Problem (Fin p.x.d)) (level : ℕ)
    (z : Bank (Design.scale (rounded P p.x.snap)) (n+1))
    (ms : List (boxGame p P level z).M) (q : View.Key (scale (rounded P p.x.snap)) → ℝ)
    (χ : Interior (scale (rounded P p.x.snap)) → Bool) (v : Point S) : Prop where
  play : Active p P level z ms q χ v
  weights : Factors (rounded P p.x.snap) z.view q χ v

def mixKeys := "normW" :: "1/omega" :: activeKeys

theorem Mixture.copy {names : List String} (g : Mixture p P level z ms q χ a)
    (f : Same a v names) (ok : ∀ s ∈ mixKeys, s ∉ names) :
    Mixture p P level z ms q χ v :=
  ⟨g.play.copy f (fun s e => ok s (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ e))),
    g.weights.copy f (ok _ (by decide)) (ok _ (by decide))⟩

theorem Active.const (g : Active p P level z ms q χ a) : Constants p (rounded P p.x.snap) a :=
  g.book.base.full.1.1.constants

set_option maxHeartbeats 1900000 in
theorem weightRun (h : Budget p (rounded P p.x.snap) (boardWidth p P level))
    (g : Active p P level z ms q χ a) :
    ∃ v, Runs p Finite.weights a v ∧ v.backend = a.backend ∧ Mixture p P level z ms q χ v := by
  let X := rounded P p.x.snap
  let b := a.set "normW" 0
  let I := Totals X z.view q χ a
  have init : I 0 b :=
    ⟨(Same.refl _).set (by decide) _,by simp,by rw [partialFirst];exact Rat.cast_zero⟩
  have cnt : ⌊val b.mem (r "hyps")⌋₊ = allHyps p.x.d := by
    rw [reg,init.same.num _ (by decide),g.const.hyps,Nat.floor_natCast];rfl
  have fuel : allHyps p.x.d ≤ p.K := (Tariff.Finite.fits X).hyp.trans h.fuel
  have step i (lt : i<allHyps p.x.d) (v : Point S) (f : I i v) :
      ∃ y, Runs p weightBlock (v.set "u" i) y ∧ I (i+1) y := by
    obtain ⟨l,rfl⟩ := hypAt (D:=p.x.d) lt
    have r' := g.copy (f.same.set (s:="u") (by decide) (hypNum l)) (by decide)
    exact weightStep h g.table.size f ⟨r'.const,rfl,r'.table.signs,r'.table.values⟩
  obtain ⟨v,run,f⟩ := iterate (p:=p) (s:="u") (R:=I) cnt fuel init step
  have sum := f.sum
  rw [allHyps,partialLast hypBound] at sum
  exact ⟨v,(Runs.set (n:="normW") (e:=0) (a:=a) rfl (fit_zero _)).cons (run.cons Runs.skip),
    f.same.state,g.copy f.same (by decide),fun l => f.copied l (hypBound _),sum⟩

end FixedPoint.Online.Proof.Rational
