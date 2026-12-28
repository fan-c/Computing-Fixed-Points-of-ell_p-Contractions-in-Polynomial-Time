import Machine.FnFeature

noncomputable section
namespace FixedPoint.Online.Proof.Rational
open Bits Cells Selection RatGame
variable {S : Type} {p : Env S} {a v u : Point S} {m n i j k w : ℕ}
  {b : Tariff.Size} {D : Band b} {x y r₀ : ℝ}

open Design
variable [NeZero p.x.d] {P : Problem (Fin p.x.d)} {level : ℕ}
  {z : Bank (Design.scale (rounded P p.x.snap)) (n+1)}

def edgeKeys := "e" :: featureKeys

abbrev Features (X : Data (Fin p.x.d)) {n : ℕ} (z : Bank (Design.scale X) (n+1))
    (d : Fin p.x.d) (e : (Design.scale X).Edge) (v : Point S) :=
  Feature (X:=X) (Design.scale X) z.view d e d.val v

theorem featureCopy {X : Data (Fin p.x.d)} {z : Bank (Design.scale X) (n+1)}
    {d : Fin p.x.d} {e : (Design.scale X).Edge}
    (q : Features (p:=p) X z d e a)
    (eq : ∀ k, feat v d.val e.val k = feat a d.val e.val k) :
    Features (p:=p) X z d e v := ⟨fun k => by rw [eq,q.entry]⟩

structure Edges (p : Env S) [NeZero p.x.d] (P : Problem (Fin p.x.d))
    (z : Bank (Design.scale (rounded P p.x.snap)) (n+1))
    (d : Fin p.x.d) (a : Point S) (i : ℕ) (v : Point S) : Prop where
  same : Same a v edgeKeys
  other : ∀ l j k, l ≠ d.val → feat v l j k = feat a l j k
  done : ∀ e : (Design.scale (rounded P p.x.snap)).Edge, e.val < i →
    Features (p:=p) (rounded P p.x.snap) z d e v

set_option maxHeartbeats 1700000 in
theorem featureAxis (size : Games.Fits p P level)
    (h : Budget p (rounded P p.x.snap) (boardWidth p P level))
    {d : Fin p.x.d}
    (g : Measured (rounded P p.x.snap) (z.axis d) ((boardWidth p P level).W 0))
    (data : Complete p P level n z a) (axis : num a "j" = d.val) :
    ∃ v, Runs p (times "e" (r "N"+1) featureCmd) a v ∧
      Edges p P z d a ((Design.scale (rounded P p.x.snap)).N+1) v := by
  let X := rounded P p.x.snap
  let s := Design.scale X
  have len : ⌊val a.mem (r "N"+1)⌋₊ = s.N+1 := by
    change ⌊num a "N"+1⌋₊ = _
    rw [data.1.constants.countN,← Nat.cast_succ,Nat.floor_natCast]
  have init : Edges p P z d a 0 a := ⟨.refl _,fun _ _ _ _ => rfl,by simp⟩
  apply iterate (p:=p) (R:=Edges p P z d a) len ((Tariff.Finite.fits X).edges.trans h.fuel) init
  intro i hi u c
  let e : s.Edge := ⟨i,hi⟩
  have first : Same u (u.set "e" i) ["e"] := (Same.refl _).set (by decide) _
  have f : Same a (u.set "e" i) edgeKeys := c.same.set (by decide) _
  have here := data.copy f (by decide)
  obtain ⟨v,run,fr,keep,value⟩ := featureRun (d:=d) (e:=e) size h g here
    ((f.num _ (by decide)).trans axis) rfl
  refine ⟨v,run,f.trans (fr.more (by decide)),?_,?_⟩
  · intro l j k ne
    rw [keep _ _ _ (Or.inl ne)]
    exact (first.heap "3/feature" (by decide) _ _ _).trans (c.other l j k ne)
  intro j hj
  rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hl|hl
  · apply featureCopy (c.done j hl)
    intro k
    rw [keep _ _ _ (Or.inr hl.ne)]
    exact first.heap "3/feature" (by decide) _ _ _
  · have id : j=e := Fin.ext hl
    subst j;exact value

def Full (p : Env S) [NeZero p.x.d] (P : Problem (Fin p.x.d)) (level n : ℕ)
    (z : Bank (Design.scale (rounded P p.x.snap)) (n+1)) (v : Point S) :=
  Complete p P level n z v ∧ ∀ d e, Features (p:=p) (rounded P p.x.snap) z d e v

set_option maxHeartbeats 1900000 in
theorem coarseFeatures (size : Games.Fits p P level)
    (hp : (p.x.p:ℝ) = P.p) (he : (p.x.eps:ℝ) = P.ε)
    (hn : n+1 ≤ (rounded P p.x.snap).rounds) (rd : Game.Ready z)
    (data : Complete p P level n z a) :
    ∃ v, Runs p Finite.coarseFeatures a v ∧ Full p P level n z v := by
  let X := rounded P p.x.snap
  have h := budgetFrom size hp he
  have count : ⌊val a.mem (r "d")⌋₊ = p.x.d := by
    rw [reg,data.1.constants.d,Nat.floor_natCast,Fintype.card_fin]
  let I (i : ℕ) (v : Point S) := Complete p P level n z v ∧
    ∀ d : Fin p.x.d, d.val < i → ∀ e, Features (p:=p) X z d e v
  have init : I 0 a := ⟨data,by simp⟩
  have step (i) (hi : i < p.x.d) (u : Point S) (pre : I i u) :
      ∃ v, Runs p (times "e" (r "N"+1) featureCmd) (u.set "j" i) v ∧ I (i+1) v := by
    let d : Fin p.x.d := ⟨i,hi⟩
    have frame : Same u (u.set "j" i) ["j"] := (Same.refl _).set (by decide) _
    have c := pre.1.copy frame (by decide)
    have g := measured hn rd (gameSize (p:=p) P level) d
    obtain ⟨v,run,f⟩ := featureAxis (d:=d) size h g c rfl
    refine ⟨v,run,c.copy f.same (by decide),?_⟩
    intro j hj e
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with l|l
    · apply featureCopy (pre.2 j l e)
      intro k
      rw [f.other _ _ _ l.ne]
      exact frame.heap "3/feature" (by decide) _ _ _
    · have id : j=d := Fin.ext l
      subst j;exact f.done e e.isLt
  have fuel : p.x.d ≤ p.K := by
    have dim := (Tariff.Finite.fits X).dim.trans h.fuel
    rw [Fintype.card_fin] at dim;exact dim
  obtain ⟨v,run,c,tables⟩ := iterate (p:=p) (s:="j") (R:=I) count fuel init step
  exact ⟨v,run,c,fun j => tables j j.isLt⟩

end FixedPoint.Online.Proof.Rational
