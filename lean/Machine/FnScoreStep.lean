import Machine.FnScores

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

structure Scoring (p : Env S) [NeZero p.x.d] (P : Problem (Fin p.x.d)) (level : ℕ)
    (z : Bank (Design.scale (rounded P p.x.snap)) (n+1))
    (k : Fin p.x.d → Fin (scale (rounded P p.x.snap)).N)
    (x : Inner.Key (scale (rounded P p.x.snap)).shape → ℝ) (a : Point S) (i : ℕ) (v : Point S) : Prop where
  same : Same a v scoreNames
  score : (num v "score":ℝ) = partialSum Fin.val (loss (p:=p) (rounded P p.x.snap) z.view k x) i
  stored : ∀ j : Fin p.x.d, j.val < i →
    (cell v "1/G" j.val 0:ℝ) = Gval (p:=p) (rounded P p.x.snap) z.view k x j

set_option maxHeartbeats 2000000 in
theorem scoreOne (h : Budget p (rounded P p.x.snap) (boardWidth p P level))
    (g : Located p P level z ms q k₁ ts x₁ a)
    (reply : vector p.x.d a.mem.reply = (rounded P p.x.snap).O
      (point (scale (rounded P p.x.snap)) z.view k₁ x₁))
    (f : Scoring p P level z k₁ x₁ a d.val v) :
    ∃ y, Runs p scoreCmd (v.set "j" d.val) y ∧ Scoring p P level z k₁ x₁ a (d.val+1) y := by
  let X := rounded P p.x.snap
  let B := boardWidth p P level
  let G := Gval (p:=p) X z.view k₁ x₁
  let L := loss (p:=p) X z.view k₁ x₁
  let b := v.set "j" d.val
  let t := val b.mem residualExpr
  have ft : Same a b scoreNames := f.same.set (by decide) _
  have ri : ⌊val b.mem (r "j")⌋₊ = d.val := Nat.floor_natCast _
  have et : (t:ℝ) = G d := by
    change (((1-num b "gamma")*part b.mem.reply ⌊val b.mem (r "j")⌋₊ -
      cell b "1/point" ⌊val b.mem (r "j")⌋₊ 0:ℚ):ℝ) = _
    rw [ri,ft.reply,ft.num _ (by decide),ft.cell _ (by decide),Rat.cast_sub,Rat.cast_mul,
      Rat.cast_sub,Rat.cast_one,g.const.gamma,(g.site d).point]
    exact congrArg (fun t => (1-X.γ)*t - _) (congrFun reply d)
  let c := b.write ⟨"1/G",d.val,0,0⟩ t
  let r₁ := mag (at₁ "G" (r "j"))
  let u := c.set "abs" (val c.mem r₁)
  have ab : (val c.mem r₁:ℝ) = |G d| := by
    change ((max (cell c "1/G" ⌊val b.mem (r "j")⌋₊ 0)
      (0-cell c "1/G" ⌊val b.mem (r "j")⌋₊ 0):ℚ):ℝ) = _
    rw [ri,zero_sub,Rat.cast_max,Rat.cast_neg,← abs_eq_max_neg]
    unfold c;rw [afterWrite,if_pos (by simp),et]
  have small := g.residualWidth h d
  have fu : Same a u scoreNames := (ft.write (by decide) _ _ _).set (by decide) _
  obtain ⟨w,pow,fr,pe⟩ := runPower (e:=r "abs") h (g.copy fu (by decide)).const ab
    (absWidth small) (by decide) (by decide)
  let update := r "score"+r "abs"*r "pw"
  let y := w.set "score" (val w.mem update)
  have sum : (val w.mem update:ℝ) = partialSum Fin.val L (d.val+1) := by
    change ((num w "score"+num w "abs"*num w "pw":ℚ):ℝ) = _
    rw [partialNext (ord:=Fin.val) (fun _ _ e => Fin.ext e) L d,Rat.cast_add,Rat.cast_mul,
      fr.num "score" (by decide),fr.num "abs" (by decide),pe]
    exact congrArg₂ (· + ·) f.score (congrArg (· * X.power |G d|) ab)
  have size : Short (B.W 17) (partialSum Fin.val L (d.val+1)) :=
    partialSize (l:=16) B (Tariff.Finite.fits X).dim
      (fun j => (g.lossWidth h j).up (by unfold B;omega)) _ _
  refine ⟨y,Runs.cons (Runs.put (n:="1/G") ri rfl rfl rfl (store (h.cap (by decide)) small et))
    ((setReal (s:="abs") (absWidth small) (h.cap (by decide)) ab).cons (pow.cons
      ((setReal (s:="score") size (h.cap (by decide)) sum).cons .skip))),
    (fu.trans (fr.more (by decide))).set (by decide) _,sum,?_⟩
  intro j lt
  change (cell w "1/G" j.val 0:ℝ) = _
  rw [fr.cell _ (by decide)]
  change (cell c "1/G" j.val 0:ℝ) = _
  unfold c;rw [afterWrite]
  rcases Nat.lt_succ_iff_lt_or_eq.mp lt with e|e
  · rw [if_neg (by simp [e.ne])];exact f.stored j e
  have id : j=d := Fin.ext e
  subst j;rw [if_pos (by simp)];exact et

end FixedPoint.Online.Proof.Rational
