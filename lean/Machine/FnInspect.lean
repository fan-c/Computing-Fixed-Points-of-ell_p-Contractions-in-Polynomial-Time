import Machine.FnSpinFlip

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

open Flip
variable {d : Fin p.x.d} {t : Fin ((scale (rounded P p.x.snap)).N-1)}

def eligibleAt (p : Env S) [NeZero p.x.d] (P : Problem (Fin p.x.d))
    (z : Bank (Design.scale (rounded P p.x.snap)) (n+1))
    (q : View.Key (scale (rounded P p.x.snap)) → ℝ)
    (χ : Interior (scale (rounded P p.x.snap)) → Bool)
    (i : Interior (scale (rounded P p.x.snap))) :=
  Allowed (X:=rounded P p.x.snap) z.view q χ i

set_option maxHeartbeats 1800000 in
theorem inspectOne (h : Budget p (rounded P p.x.snap) (boardWidth p P level))
    (g : Mixture p P level z ms q χ a) (axis : num a "j" = d.val)
    (edge : num a "e" = (t.val+1:ℕ)) (no : num a "again" = 0) :
    ∃ v, Runs p inspect a v ∧ v.backend = a.backend ∧ num v "j" = d.val ∧
      ((num v "again" = 0 ∧ ¬eligibleAt p P z q χ (d,t) ∧ Mixture p P level z ms q χ v) ∨
       (num v "again" = 1 ∧ eligibleAt p P z q χ (d,t) ∧ Active p P level z ms q (flip χ (d,t)) v)) := by
  have act := triggerTest g.play axis edge
  by_cases yes : val a.mem trigger = 1
  · obtain ⟨v,rn,f,value⟩ := project h g axis edge
    have ok := g.copy f (by decide)
    have j := (f.num "j" (by decide)).trans axis
    have k := (f.num "e" (by decide)).trans edge
    have hit : val v.mem threshold = 1 ↔ eligibleAt p P z q χ (d,t) := by
      rw [thresholdTest,value]
      exact ⟨fun c => ⟨(act.mp yes).2,c⟩,fun c => c.2⟩
    by_cases flag : val v.mem threshold = 1
    · obtain ⟨u,go,b,c,e,after⟩ := turn ok.play j k
      exact ⟨u,Walk.ifYes yes (rn.append (.cons (Walk.ifYes flag go) .nil)).blockRun,b.trans f.state,
        c,.inr ⟨e,hit.mp flag,after⟩⟩
    exact ⟨v,Walk.ifYes yes (rn.append (.cons (Walk.ifNo flag) .nil)).blockRun,f.state,j,
      .inl ⟨(f.num _ (by decide)).trans no,hit.not.mp flag,ok⟩⟩
  exact ⟨a,Walk.ifNo yes,rfl,axis,.inl ⟨no,fun e => yes (act.mpr ⟨no,e.1⟩),g⟩⟩

def SpinState (p : Env S) [NeZero p.x.d] (P : Problem (Fin p.x.d)) (level : ℕ)
    (z : Bank (Design.scale (rounded P p.x.snap)) (n+1))
    (ms : List (boxGame p P level z).M) (q : View.Key (scale (rounded P p.x.snap)) → ℝ)
    (χ : Interior (scale (rounded P p.x.snap)) → Bool) (i : ℕ) (v : Point S) :=
  (num v "again" = 0 ∧ (∀ j, order2 j < i → ¬eligibleAt p P z q χ j) ∧
    Mixture p P level z ms q χ v) ∨
  (num v "again" = 1 ∧ ∃ j, eligibleAt p P z q χ j ∧ Active p P level z ms q (flip χ j) v)

theorem carrySpin {names : List String} (s : SpinState p P level z ms q χ i a)
    (f : Same a v names) (fresh : ∀ t ∈ "again" :: mixKeys, t ∉ names) :
    SpinState p P level z ms q χ i v := by
  have k := f.num "again" (fresh _ (by decide))
  rcases s with ⟨c,no,g⟩|⟨c,j,e,g⟩
  · exact .inl ⟨k.trans c,no,g.copy f (fun s d => fresh s (List.mem_cons_of_mem _ d))⟩
  exact .inr ⟨k.trans c,j,e,g.copy f (fun s d => fresh s (List.mem_cons_of_mem _
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ d))))⟩

theorem spinConst (s : SpinState p P level z ms q χ i a) : Constants p (rounded P p.x.snap) a := by
  rcases s with ⟨_,_,g⟩|⟨_,_,_,g⟩
  · exact g.play.const
  · exact g.const

end FixedPoint.Online.Proof.Rational
