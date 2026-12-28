import Machine.FnCross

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

theorem pickOne (h : Budget p (rounded P p.x.snap) (boardWidth p P level))
    (g : Mixture p P level z ms q χ a) (axis : num a "j" = d.val) :
    ∃ (j : Fin (scale (rounded P p.x.snap)).N) (v : Point S), Runs p choiceCmd a v ∧
      Mixture p P level z ms q χ v ∧ Recorded a v ms.length d.val j.val ∧
      CrossAt p P z q χ d j := by
  let s := scale (rounded P p.x.snap)
  let b := a.set "found" 0
  have f : Same a b ["found"] := (Same.refl _).set (by decide) _
  let k : Fin s.N := ⟨0,lt_trans (by decide : 0 < 1) s.many⟩
  have zero : k.castSucc = 0 := Fin.ext rfl
  have prev : z.view.v s d k.castSucc = 0 := by rw [zero];exact (s.ends (z.view.valid d)).1
  obtain ⟨j,y,path,m,save,c⟩ := findCross (k₀:=k) (d:=d) h (g.copy f (by decide))
    axis rfl s.N (Nat.zero_add _) (.inl prev)
  have len : ⌊val b.mem (r "N")⌋₊ = s.N := by rw [reg,f.num _ (by decide),
    g.play.const.countN,Nat.floor_natCast]
  have fuel : s.N ≤ p.K := (Nat.le_succ _).trans
    ((Tariff.Finite.fits (rounded P p.x.snap)).edges.trans h.fuel)
  have go : Runs p (.loop "i" (r "N") seeking testChoice) b y :=
    fun t => .internal (by simp [Point.cursor,step,dispatch,len,fuel,k]) rfl rfl (path t)
  have guard : Runs p (.guard (r "found")) y y := .guard save.flag
  exact ⟨j,y,(Runs.set (a:=a) (n:="found") (e:=0) rfl (fit_zero _)).cons (go.cons
    (guard.cons Runs.skip)),m,save.prevState f (by decide) (by decide),c⟩

structure Picked (p : Env S) [NeZero p.x.d] (P : Problem (Fin p.x.d)) (level : ℕ)
    (z : Bank (Design.scale (rounded P p.x.snap)) (n+1))
    (ms : List (boxGame p P level z).M) (q : View.Key (scale (rounded P p.x.snap)) → ℝ)
    (k : Fin p.x.d → Fin (scale (rounded P p.x.snap)).N) (v : Point S) : Prop where
  book : Book p P level z ms v
  room : ms.length < (boxGame p P level z).N
  outer : num v "outer" = ms.length
  size : Rates (rounded P p.x.snap) (boardWidth p P level) z.view q
  raw : ∀ (d : Fin p.x.d) (e : (scale (rounded P p.x.snap)).Edge) l, (response v l d.val e.val:ℝ) = line (rounded P p.x.snap) z.view q d e l
  keys : ∀ d : Fin p.x.d, chosenAt v ms.length d.val (k d).val

set_option maxHeartbeats 1500000 in
theorem scan (h : Budget p (rounded P p.x.snap) (boardWidth p P level))
    (g : Mixture p P level z ms q χ a) :
    ∃ k v, Runs p Finite.choose a v ∧ v.backend = a.backend ∧
      signChange z.view (scale (rounded P p.x.snap)) q χ k ∧ Picked p P level z ms q k v := by
  let s := scale (rounded P p.x.snap)
  let I (i : ℕ) (v : Point S) := v.backend = a.backend ∧ Mixture p P level z ms q χ v ∧
    ∀ d : Fin p.x.d, d.val < i → ∃ k : Fin s.N, CrossAt p P z q χ d k ∧ chosenAt v ms.length d.val k.val
  have base : I 0 a := ⟨rfl,g,by simp⟩
  have step i (hi : i < p.x.d) (u : Point S) (c : I i u) :
      ∃ v, Runs p choiceCmd (u.set "j" i) v ∧ I (i+1) v := by
    let d : Fin p.x.d := ⟨i,hi⟩
    have f : Same u (u.set "j" i) ["j"] := (Same.refl _).set (by decide) _
    obtain ⟨j,v,run,m,t,cross⟩ := pickOne (d:=d) h (c.2.1.copy f (by decide)) rfl
    refine ⟨v,run,t.back.trans c.1,m,?_⟩
    intro l hl
    rcases Nat.lt_succ_iff_lt_or_eq.mp hl with lt|eq
    · obtain ⟨k,b,z⟩ := c.2.2 l lt
      exact ⟨k,b,t.prev _ _ lt (chosenCopy z f (by decide) (by decide))⟩
    have e : l=d := Fin.ext eq
    subst l;exact ⟨j,cross,t.current⟩
  obtain ⟨v,run,back,m,c⟩ := iterate (p:=p) (s:="j") (R:=I) (dimension g.play.const)
    (axisRoom h) base step
  choose k cross keys using fun d => c d d.isLt
  exact ⟨k,v,run,back,cross,m.play.book,m.play.space,m.play.outer,m.play.table.size,
    fun d e l => (m.play.table.values d e).raw l,keys⟩

end FixedPoint.Online.Proof.Rational
