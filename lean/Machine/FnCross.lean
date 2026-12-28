import Machine.FnChoiceWrite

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

variable {k₀ : Fin (scale (rounded P p.x.snap)).N}

theorem Recorded.prevState {names : List String} (g : Recorded v u n j k)
    (f : Same a v names) (c : "1/chosen" ∉ names) (b : "2/key" ∉ names) : Recorded a u n j k :=
  ⟨g.back.trans f.state,g.flag,g.current,fun i t lt h => g.prev i t lt (chosenCopy h f c b)⟩

def CrossAt (p : Env S) [NeZero p.x.d] (P : Problem (Fin p.x.d))
    (z : Bank (Design.scale (rounded P p.x.snap)) (n+1))
    (q : View.Key (scale (rounded P p.x.snap)) → ℝ)
    (χ : Interior (scale (rounded P p.x.snap)) → Bool) (d : Fin p.x.d)
    (k : Fin (scale (rounded P p.x.snap)).N) :=
  let s := scale (rounded P p.x.snap)
  (z.view.v s d k.castSucc = 0 ∨ 0 < pooled z.view s q χ d k.castSucc) ∧
  (z.view.v s d k.succ = 1 ∨ pooled z.view s q χ d k.succ ≤ 0)

omit [NeZero p.x.d] in
theorem stopSeek (v : Point S) (flag : num v "found" = 1) (n i : ℕ) :
    ∀ t, Path p (.iter "i" i n seeking testChoice::t) v t v := by
  intro t
  cases n with
  | zero => exact .internal rfl rfl rfl .refl
  | succ n =>
    have e : val (push v.mem ⟨"i",0,0,0⟩ i) seeking ≠ 1 := by
      change (if num v "found" = 0 then (1:ℚ) else 0) ≠ 1
      simp [flag]
    exact .internal (by simp [Point.cursor,step,dispatch,e]) rfl rfl .refl

set_option maxHeartbeats 2200000 in
theorem findCross (h : Budget p (rounded P p.x.snap) (boardWidth p P level))
    (g : Mixture p P level z ms q χ a) (axis : num a "j" = d.val)
    (flag : num a "found" = 0) (fuel : ℕ)
    (rem : k₀.val+fuel=(scale (rounded P p.x.snap)).N)
    (prev : let s := scale (rounded P p.x.snap)
      z.view.v s d k₀.castSucc = 0 ∨ 0 < pooled z.view s q χ d k₀.castSucc) :
    ∃ (j : Fin (scale (rounded P p.x.snap)).N) (y : Point S), (∀ t, Path p (.iter "i" k₀.val fuel seeking testChoice::t) a t y) ∧
      Mixture p P level z ms q χ y ∧ Recorded a y ms.length d.val j.val ∧ CrossAt p P z q χ d j := by
  induction fuel generalizing k₀ a with
  | zero => omega
  | succ n ih =>
    let X := rounded P p.x.snap
    let b := a.set "i" k₀.val
    have f : Same a b ["i"] := (Same.refl _).set (by decide) _
    obtain ⟨v,rn,s,hit⟩ := pooling (k₀:=k₀) (d:=d) h (g.copy f (by decide)) axis rfl
    have m := (g.copy f (by decide)).copy s (by decide)
    have d₀ : val (push a.mem ⟨"i",0,0,0⟩ k₀.val) seeking = 1 := by
      change (if num a "found" = 0 then (1:ℚ) else 0) = 1;rw [if_pos flag]
    have tick (y : Point S) (e : Runs p (onlyIf reach saveChoice) v y) (u : Point S)
        (tail : ∀ t, Path p (.iter "i" (k₀.val+1) n seeking testChoice::t) y t u) :
        ∀ t, Path p (.iter "i" k₀.val (n+1) seeking testChoice::t) a t u := by
      have st : Runs p testChoice b y := (rn.append (.cons e .nil)).blockRun
      exact fun t => .internal (b:=a.set "i" k₀.val)
        (by simp [Point.cursor,step,dispatch,d₀,Point.set,Point.write]) rfl rfl
        ((st _).join (tail t))
    have j := (s.num "j" (by decide)).trans axis
    by_cases yes : val v.mem reach = 1
    · obtain ⟨y,run,ok,save⟩ := choiceWrite (k₀:=k₀) (d:=d) h m j (s.num _ (by decide))
      refine ⟨k₀,y,tick y (Walk.ifYes yes run) y (stopSeek y save.flag _ _),ok,
        (save.prevState s (by decide) (by decide)).prevState f (by decide) (by decide),prev,?_⟩
      rcases hit.mp yes with last|low
      · left
        have eq : k₀.succ = Fin.last (scale X).N := Fin.ext last
        rw [eq];exact ((scale X).ends (z.view.valid d)).2
      exact .inr low
    have miss := hit.not.mp yes
    push Not at miss
    let k : Fin (scale X).N := ⟨k₀.val+1,lt_of_le_of_ne k₀.isLt miss.1⟩
    have below : k.val+n = (scale X).N := by change k₀.val+1+n = _;rw [add_assoc,add_comm 1];exact rem
    obtain ⟨i,y,rn',ok,out,c⟩ := ih (a:=v) (k₀:=k) m j ((s.num _ (by decide)).trans flag)
      below (.inr miss.2)
    exact ⟨i,y,tick v (Walk.ifNo yes) y rn',ok,
      (out.prevState s (by decide) (by decide)).prevState f (by decide) (by decide),c⟩

end FixedPoint.Online.Proof.Rational
