import Machine.FnInspect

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

theorem spinStep (h : Budget p (rounded P p.x.snap) (boardWidth p P level))
    (s : SpinState p P level z ms q χ (flat d t) a) (axis : num a "j" = d.val) :
    ∃ v, Runs p attempt (a.set "i" t.val) v ∧ v.backend = a.backend ∧
      SpinState p P level z ms q χ (flat d t+1) v ∧ num v "j" = d.val := by
  let u := a.set "i" t.val
  let b := u.set "e" (t.val+1:ℕ)
  have f : Same a b ["i","e"] := ((Same.refl _).set (by decide) _).set (by decide) _
  have step : Runs p (set "e" (r "i"+1)) u b := by
    have fit := (Tariff.Finite.fits (rounded P p.x.snap)).edges.trans h.digit
    exact .set (show val u.mem (r "i"+1) = ↑(t.val+1:ℕ) from (Nat.cast_succ _).symm)
      (fit_nat (p:=p) (by omega))
  rcases carrySpin s f (by decide) with ⟨c,no,g⟩|⟨c,i,e,g⟩
  · obtain ⟨v,run,prev,j,r'⟩ := inspectOne (d:=d) (t:=t) h g axis rfl c
    refine ⟨v,step.cons (run.cons Runs.skip),prev,?_,j⟩
    rcases r' with ⟨a₁,a₂,a₃⟩|⟨a₁,a₂,a₃⟩
    · refine .inl ⟨a₁,?_,a₃⟩
      intro i lt
      rcases Nat.lt_succ_iff_lt_or_eq.mp lt with lt|eq
      · exact no _ lt
      have e : i = (d,t) := unique2 eq
      rw [e];exact a₂
    exact .inr ⟨a₁,(d,t),a₂,a₃⟩
  have skip : val b.mem trigger ≠ 1 := by
    intro eq
    have ne := ((triggerTest (d:=d) (t:=t) g axis rfl).mp eq).1
    exact one_ne_zero (c.symm.trans ne)
  exact ⟨b,step.cons ((Walk.ifNo skip).cons Runs.skip),rfl,.inr ⟨c,i,e,g⟩,axis⟩

set_option maxHeartbeats 1800000 in
theorem signs (h : Budget p (rounded P p.x.snap) (boardWidth p P level))
    (q : View.Key (scale (rounded P p.x.snap)) → ℝ)
    (ms : List (boxGame p P level z).M) :
    Bang.Scan p (View.T (scale (rounded P p.x.snap))) (xi z.view (scale (rounded P p.x.snap)) q)
      (Active p P level z ms q) (Mixture p P level z ms q) := by
  intro i _ χ a g _
  let X := rounded P p.x.snap
  let y := a.set "spin" i
  have f : Same a y ["spin"] := (Same.refl _).set (by decide) _
  obtain ⟨v,w,back,m⟩ := weightRun h (g.copy f (by decide))
  let b := v.set "again" 0
  have change : Same v b ["again"] := (Same.refl _).set (by decide) _
  let I (i : ℕ) (v : Point S) := v.backend = a.backend ∧ SpinState p P level z ms q χ i v
  have base : I 0 b := ⟨back,.inl ⟨rfl,by simp,m.copy change (by decide)⟩⟩
  have idx (j : Fin p.x.d) u (s : I (j.val*((scale X).N-1)) u) :
      I (j.val*((scale X).N-1)) (u.set "j" j.val) :=
    ⟨s.1,carrySpin (names:=["j"]) s.2 ((Same.refl _).set (by decide) _) (by decide)⟩
  have next (j : Fin p.x.d) v (q : I (j.val*((scale X).N-1)) v) :
      ⌊val (v.set "j" j.val).mem (r "N"-1)⌋₊ = (scale X).N-1 :=
    oneLess (spinConst (idx j v q).2)
  have step (d : Fin p.x.d) (t : Fin ((scale X).N-1)) (u : Point S)
      (s : I (flat d t) u) (j : num u "j" = d.val) :
      ∃ v, Runs p attempt (u.set "i" t.val) v ∧ I (flat d t+1) v ∧ num v "j" = d.val := by
    obtain ⟨v,r,b,c,k⟩ := spinStep h s.2 j
    exact ⟨v,r,⟨b.trans s.1,c⟩,k⟩
  obtain ⟨u,rn,bk,done⟩ := traverse (p:=p) (R:=I) (j:="j") (e:="i") (dimension (spinConst base.2))
    (axisRoom h) (edgeRoom h) base next step idx
  refine ⟨u,w.cons ((Runs.set (n:="again") (a:=v) (e:=0) rfl (fit_zero _)).cons
    (rn.cons Runs.skip)),bk,?_⟩
  rcases done with ⟨c,no,r⟩|yes
  · exact .inl ⟨c,fun i => no i (flatLt i.1 i.2),r⟩
  exact .inr yes

end FixedPoint.Online.Proof.Rational
