import Machine.FnTableRun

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

structure Matrix (X : Data (Fin p.x.d)) (B : Band (Tariff.Finite.capacity X))
    {b : FixedPoint.State (Fin p.x.d)} (w : View b) (q : View.Key (scale X) → ℝ)
    (χ : Interior (scale X) → Bool) (v : Point S) : Prop where
  size : Rates X B w q
  inside : (w.box (scale X)).inside q
  values : ∀ d e, ReadLine X w q d e v
  signs : ∀ i : Interior (scale X), (cell v "2/chi" i.1.val (i.2.val+1):ℝ) = Flip.sign (χ i)

structure Active (p : Env S) [NeZero p.x.d] (P : Problem (Fin p.x.d)) (level : ℕ)
    (z : Bank (Design.scale (rounded P p.x.snap)) (n+1))
    (ms : List (boxGame p P level z).M) (q : View.Key (scale (rounded P p.x.snap)) → ℝ)
    (χ : Interior (scale (rounded P p.x.snap)) → Bool) (v : Point S) : Prop where
  book : Book p P level z ms v
  space : ms.length < (boxGame p P level z).N
  outer : num v "outer" = ms.length
  table : Matrix (p:=p) (rounded P p.x.snap) (boardWidth p P level) z.view q χ v

def activeKeys := "2/chi" :: (lineKeys ++ ("outer" :: bookKeys))

theorem Active.copy {names : List String} (g : Active p P level z ms q χ a)
    (f : Same a v names) (ok : ∀ s ∈ activeKeys, s ∉ names) :
    Active p P level z ms q χ v :=
  ⟨bookCopy g.book f (fun s e => ok s (List.mem_cons_of_mem _
      (List.mem_append_right _ (List.mem_cons_of_mem _ e)))),g.space,
    (f.num _ (ok _ (by decide))).trans g.outer,
    g.table.size,g.table.inside,fun d e => (g.table.values d e).copy f
      (fun s e => ok s (List.mem_cons_of_mem _ (List.mem_append_left _ e))),
    fun i => (congrArg Rat.cast (f.cell _ (ok _ (by decide)) _ _)).trans (g.table.signs i)⟩

set_option maxHeartbeats 2300000 in
theorem outerData (h : Budget p (rounded P p.x.snap) (boardWidth p P level))
    (rd : Game.Ready z) (book : Book p P level z ms a)
    (r : Center (boxGame p P level z) a.mem.reply q) (space : ms.length < (boxGame p P level z).N) :
    ∃ v, Runs p Finite.table (a.set "outer" ms.length) v ∧ v.backend = a.backend ∧
      val v.mem (Online.r "flips") =
        (Flip.flipBudget (Fintype.card (Hyp (Fin p.x.d))) (View.T (scale (rounded P p.x.snap))):ℚ) ∧
      Active p P level z ms q (fun _ => true) (v.set "again" 1) := by
  have width := rates (z:=z) h (gameSize (p:=p) P level) rd (q:=q) r.short
  have f : Same a (a.set "outer" ms.length) ["outer"] := (Same.refl _).set (by decide) _
  have b := bookCopy book f (by decide)
  obtain ⟨v,run,s,lines⟩ := tableRun h width b.base.full.1.1.constants b.base.full.2
    (fun d e => (b.base.full.1.2 d).tags e) r.enc
  have table : Active p P level z ms q (fun _ => true) v :=
    ⟨bookCopy b s (by decide),space,(s.num _ (by decide)).trans rfl,width,r.inside,
      fun d e => (lines d e).1,fun i =>
        (congrArg Rat.cast (lines i.1 (View.interior _ i.2).castSucc).2).trans Rat.cast_one⟩
  have next : Same v (v.set "again" 1) ["again"] := (Same.refl _).set (by decide) _
  exact ⟨v,run,s.state,table.book.base.full.1.1.constants.spins,table.copy next (by decide)⟩

end FixedPoint.Online.Proof.Rational
