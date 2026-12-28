import Machine.FnLabelWrite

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

set_option maxHeartbeats 1500000 in
theorem labelVisit (h : Budget p (rounded P p.x.snap) (boardWidth p P level))
    (g : Gradient p P level z ms q k₁ wit a)
    (prev : Leads wit q ms.length (hypNum l) a) :
    ∃ v, Runs p labelCmd (a.set "u" (hypNum l)) v ∧ v.backend = a.backend ∧
      Gradient p P level z ms q k₁ wit v ∧ Leads wit q ms.length (hypNum l+1) v := by
  let b := a.set "u" (hypNum l)
  have fb : Same a b ["u"] := (Same.refl _).set (by decide) _
  have c := g.copy fb (by decide)
  obtain ⟨u,pre,fr,y⟩ := costRun (l:=l) h c.pair rfl
  have d := c.copy fr (by decide)
  have old := (prev.copy fb (by decide) (by decide)).copy fr (by decide) (by decide)
  have lab : num u "u" = hypNum l := fr.num _ (by decide)
  have test := improvementIff (l:=l) lab
  have eq : (num u "cost":ℝ) = rating wit q l := y
  rw [eq] at test
  by_cases e : val u.mem improvement = 1
  · obtain ⟨v,rn,st,data,w,k⟩ := saveLabel h d lab eq
    refine ⟨v,(pre.append (.cons (Walk.ifYes e rn) .nil)).blockRun,st.trans fr.state,
      data,fun _ => ⟨l,w,k,?_⟩⟩
    intro j lt
    rcases Nat.lt_succ_iff_lt_or_eq.mp lt with lt|same
    · obtain ⟨i,_,best,bound⟩ := old (by omega)
      have less := (test.mp e).resolve_left (by omega)
      rw [best] at less
      exact less.le.trans (bound j lt)
    rw [hypInject same]
  obtain ⟨nz,ge⟩ := not_or.mp (test.not.mp e)
  obtain ⟨i,pos,best,prior⟩ := old (Nat.pos_of_ne_zero nz)
  refine ⟨u,(pre.append (.cons (Walk.ifNo e) .nil)).blockRun,fr.state,d,
    fun _ => ⟨i,pos,best,?_⟩⟩
  intro j lt
  rcases Nat.lt_succ_iff_lt_or_eq.mp lt with lt|same
  · exact prior j lt
  rw [hypInject same,← best];exact le_of_not_gt ge

theorem selectLabel (h : Budget p (rounded P p.x.snap) (boardWidth p P level))
    (g : Gradient p P level z ms q k₁ wit a) :
    ∃ l v, Runs p Finite.select a v ∧ v.backend = a.backend ∧
      Gradient p P level z ms q k₁ wit v ∧ cell v "1/label" ms.length 0 = hypNum l ∧
      ∀ i, rating wit q l ≤ rating wit q i := by
  let R := fun i (v : Point S) => v.backend = a.backend ∧ Gradient p P level z ms q k₁ wit v ∧
    Leads wit q ms.length i v
  have init : R 0 a := ⟨rfl,g,fun h => (Nat.lt_irrefl _ h).elim⟩
  have len : ⌊val a.mem (r "hyps")⌋₊ = Fintype.card (Hyp (Fin p.x.d)) := by
    rw [reg,g.pair.base.const.hyps,Nat.floor_natCast]
  have step (i) (lt : i < Fintype.card (Hyp (Fin p.x.d))) (u) (v : R i u) :
      ∃ y, Runs p labelCmd (u.set "u" i) y ∧ R (i+1) y := by
    obtain ⟨l,rfl⟩ := hypAt lt
    obtain ⟨y,go,st,pair,k⟩ := labelVisit (l:=l) h v.2.1 v.2.2
    exact ⟨y,go,st.trans v.1,pair,k⟩
  obtain ⟨v,go,st,gr,lead⟩ := iterate (p:=p) (s:="u") len
    ((sideCount (rounded P p.x.snap)).trans h.fuel) init step
  obtain ⟨l,label,_,best⟩ := lead Fintype.card_pos
  exact ⟨l,v,go,st,gr,label,fun i => best i (hypBound i)⟩

end FixedPoint.Online.Proof.Rational
