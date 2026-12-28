import Machine.FnSlopeBegin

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

def clearCmd := times "a" (r "linear") (put₂ "slope" (r "outer") (r "a") 0)

set_option maxHeartbeats 1300000 in
theorem clearRow (h : Budget p (rounded P p.x.snap) (boardWidth p P level))
    (g : Paired p P level z ms q k₁ wit a) :
    ∃ v, Front p [set "err" 0,clearCmd] a v ∧ Slopes p P level z ms q k₁ wit a 0 v := by
  let X := rounded P p.x.snap
  let b := a.set "err" 0
  let R (i : ℕ) (v : Point S) := Paired p P level z ms q k₁ wit v ∧ v.backend=a.backend ∧
    num v "err" = 0 ∧ ∀ j < i, cell v "2/slope" ms.length j = 0
  have fb : Same a b ["err"] := (Same.refl _).set (by decide) _
  have init : R 0 b := ⟨g.copy fb (by decide),rfl,rfl,by simp⟩
  have len : ⌊val b.mem (r "linear")⌋₊ = linear X := by
    rw [reg,fb.num _ (by decide),g.base.const.linear,Nat.floor_natCast]
  have step (i) (_ : i < linear X) (u) (f : R i u) :
      ∃ v, Runs p (put₂ "slope" (r "outer") (r "a") 0) (u.set "a" i) v ∧ R (i+1) v := by
    let w := u.set "a" i
    have same : Same u w ["a"] := (Same.refl _).set (by decide) _
    have idx : ⌊val w.mem (r "outer")⌋₊ = ms.length := by
      rw [reg,same.num _ (by decide),f.1.base.outer,Nat.floor_natCast]
    refine ⟨w.write ⟨"2/slope",ms.length,i,0⟩ 0,
      .put idx (Nat.floor_natCast _) rfl rfl (fit_zero _),
      (f.1.copy same (by decide)).write (by decide) _ _,f.2.1,f.2.2.1,?_⟩
    intro j lt
    rw [afterWrite];split
    · rfl
    next ne =>
      have left : j ≠ i := fun e => ne ⟨rfl,rfl,e⟩
      exact f.2.2.2 j (by omega)
  obtain ⟨v,go,pr,st,err,slope⟩ := iterate (s:="a") (R:=R) len ((linearRoom X).trans h.fuel) init step
  refine ⟨v,.cons (.set rfl (fit_zero _)) (.cons go .nil),pr,st,by rw [err,Rat.cast_zero,tallyFirst],?_⟩
  intro c
  rw [tableEntry,slope _ (coordLt X c),Rat.cast_zero,tallyFirst]

structure Gradient (p : Env S) [NeZero p.x.d] (P : Problem (Fin p.x.d)) (level : ℕ)
    (z : Bank (Design.scale (rounded P p.x.snap)) (n+1))
    (ms : List (boxGame p P level z).M) (q : View.Key (scale (rounded P p.x.snap)) → ℝ)
    (k : Fin p.x.d → Fin (scale (rounded P p.x.snap)).N)
    (w : z.view.Witness (scale (rounded P p.x.snap)) k) (v : Point S) : Prop where
  pair : Paired p P level z ms q k w v
  offset : (cell v "1/intercept" ms.length 0:ℝ) = 8*FixedPoint.D w.c (z.view.mean (scale (rounded P p.x.snap)))
  slope : ∀ c, (tableEntry (p:=p) (rounded P p.x.snap) v ms.length c:ℝ) =
    z.view.slope (scale (rounded P p.x.snap)) w.c c.1 c.2.1 c.2.2
  size : Short ((boardWidth p P level).W 13) (8*FixedPoint.D w.c (z.view.mean (scale (rounded P p.x.snap))))

set_option maxHeartbeats 1800000 in
theorem gradientRun (h : Budget p (rounded P p.x.snap) (boardWidth p P level))
    (rd : Game.Ready z) (g : Paired p P level z ms q k₁ wit a) :
    ∃ v, Runs p Finite.gradient a v ∧ v.backend = a.backend ∧ Gradient p P level z ms q k₁ wit v := by
  let X := rounded P p.x.snap
  obtain ⟨b,pre,init⟩ := clearRow h g
  have two : 2 ≤ p.K := (le_trans (by decide : 2 ≤ 1024) (Tariff.Finite.capacity X).ample).trans h.fuel
  obtain ⟨v,rn,f⟩ := eachSide (c:=slopeAxis) (R:=Slopes p P level z ms q k₁ wit a)
    (dimension init.pair.base.const) (axisRoom h) two init
    (fun _ _ c => c.set (by decide)) (fun _ _ c => c.set (by decide))
    (fun _ _ c => edgeStep h rd c)
  have val8 : (val v.mem (8*r "err"):ℝ) = 8*FixedPoint.D wit.c (z.view.mean (scale X)) := by
    change ((8*num v "err":ℚ):ℝ) = _
    rw [Rat.cast_mul,f.error,offsetEq];norm_num;rfl
  have sz := (g.offsetSize h rd (Fintype.card (Hyp (Fin p.x.d)))).2
  rw [offsetEq] at sz
  let y := v.write ⟨"1/intercept",ms.length,0,0⟩ (val v.mem (8*r "err"))
  have save : Runs p (put "intercept" (r "outer") (8*r "err")) v y :=
    .put (by rw [reg,f.pair.base.outer,Nat.floor_natCast]) rfl rfl rfl (store (h.cap (by decide)) sz val8)
  refine ⟨y,(pre.append (.cons rn (.cons save .nil))).blockRun,f.state,
    f.pair.write (by decide) _ _,by unfold y;rw [afterWrite,if_pos (by simp)];exact val8,?_,sz⟩
  intro c
  exact (f.slots c).trans (slopeEq wit c)

end FixedPoint.Online.Proof.Rational
