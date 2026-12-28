import Machine.FnFaces

noncomputable section
namespace FixedPoint.Online.Proof.Rational
open Bits Cells Selection RatGame
variable {S : Type} {p : Env S} {a v u : Point S} {m n i j k w : ℕ}
  {b : Tariff.Size} {D : Band b} {x y r₀ : ℝ}

open Design
variable {D : ℕ} [NeZero D] {X : Data (Fin D)} {B : Band (Tariff.Finite.capacity X)}
  {b₀ : FixedPoint.State (Fin D)} {w₀ : View b₀} {d : Fin D} {t : (Design.scale X).Mark}
  {l : Hyp (Fin D)}

theorem chooseYes {e : E} {c y : C} (test : val a.mem e = 1) (run : Runs p c a v) :
    Runs p (.cond e c y) a v := fun _ =>
  .internal (by simp [Point.cursor,step,dispatch,test]) rfl rfl (run _)

theorem chooseNo {e : E} {c y : C} (test : val a.mem e ≠ 1) (run : Runs p y a v) :
    Runs p (.cond e c y) a v := fun _ =>
  .internal (by simp [Point.cursor,step,dispatch,test]) rfl rfl (run _)

structure ChosenFace (X : Data (Fin D)) (w : View b₀) (l : Hyp (Fin D)) (d : Fin D)
    (t : (Design.scale X).Mark) (a v : Point S) : Prop where
  same : Same a v twoNames
  low : (num v "lower":ℝ) = loFace (X:=X) (scale X) w l d t
  high : (num v "higher":ℝ) = hiFace (X:=X) (scale X) w l d t

set_option maxHeartbeats 1600000 in
theorem faceRun (h : Budget p X B) (g : Measured X (w₀.axis d) (B.W 0))
    (f : AtFace X w₀ l d t a) :
    ∃ v, Front p faceCmd a v ∧ ChosenFace X w₀ l d t a v := by
  let u := (a.set "lower" (-2)).set "higher" 2
  have A : bitsOK p.W 2 := store (h.cap (i:=0) (by decide)) (litTwo B) (by norm_num)
  have Z : bitsOK p.W (-2) := store (h.cap (i:=0) (by decide)) (litTwo B).neg (by norm_num)
  have init : Front p [set "lower" (-2),set "higher" 2] a u :=
    .cons (.set (show val a.mem (-2) = -2 from zero_sub _) Z) (.cons (.set rfl A) .nil)
  have frame : Same a u twoNames :=
    ((Same.refl _).set (s:="lower") (by decide) _).set (by decide) _
  have now : AtFace X w₀ l d t u := ⟨f.hyp,f.axis,f.pos,
    f.data.copy (fun s e _ _ => frame.cell s ((by decide : ∀ s ∈ arrays, s ∉ twoNames) s e) _ _)⟩
  have lo : (num u "lower":ℝ) = -2 := by change ((-2:ℚ):ℝ) = _;norm_num
  have hi : (num u "higher":ℝ) = 2 := by change ((2:ℚ):ℝ) = _;norm_num
  have short : Short (B.W 12) (w₀.scale (scale X) d t) := capShort h g (w₀.valid d) t
  let x := val u.mem (Finite.cap (r "j") (r "c"))
  by_cases eqn : d=l.1
  · have yes := now.matchAxis.mpr eqn
    by_cases pos : l.2=true
    · have wrap {v : Point S} (run : Runs p posFix u v) : Front p faceCmd a v :=
        init.append (.cons (Walk.ifYes yes (chooseYes (now.sign.mpr pos) run)) .nil)
      by_cases lt : (w₀.piece (scale X) d t).b < w₀.m d
      · have ok : bitsOK p.W x := store (h.cap (by decide)) short now.cap
        have run : Runs p posFix u (u.set "lower" x) :=
          Walk.ifYes (now.left.mpr lt) (.set rfl ok)
        refine ⟨_,wrap run,frame.set (by decide) _,?_,?_⟩
        · rw [loFace,if_pos ⟨eqn,pos,lt⟩];exact now.cap
        · simp only [hiFace,pos,Bool.true_eq_false,and_false,false_and,if_false];exact hi
      exact ⟨u,wrap (Walk.ifNo (now.left.not.mpr lt)),frame,
        by rw [loFace,if_neg (fun e => lt e.2.2)];exact lo,
        by rw [hiFace,if_neg (fun e => by simpa [pos] using e.2.1)];exact hi⟩
    have neg : l.2=false := Bool.eq_false_iff.mpr pos
    have wrap {v : Point S} (run : Runs p negFix u v) : Front p faceCmd a v :=
      init.append (.cons (Walk.ifYes yes (chooseNo (now.sign.not.mpr pos) run)) .nil)
    by_cases lt : w₀.m d < (w₀.piece (scale X) d t).a
    · have e : ((-x:ℚ):ℝ) = -w₀.scale (scale X) d t := by rw [Rat.cast_neg];exact congrArg Neg.neg now.cap
      have ok : bitsOK p.W (-x) := store (h.cap (by decide)) short.neg e
      have run : Runs p negFix u (u.set "higher" (-x)) :=
        Walk.ifYes (now.right.mpr lt) (.set (zero_sub x) ok)
      exact ⟨_,wrap run,frame.set (by decide) _,
        by rw [loFace,if_neg (fun e => pos e.2.1)];exact lo,
        by rw [hiFace,if_pos ⟨eqn,neg,lt⟩];exact e⟩
    exact ⟨u,wrap (Walk.ifNo (now.right.not.mpr lt)),frame,
      by rw [loFace,if_neg (fun e => pos e.2.1)];exact lo,
      by rw [hiFace,if_neg (fun e => lt e.2.2)];exact hi⟩
  have run : Runs p switchFace u u := Walk.ifNo (now.matchAxis.not.mpr eqn)
  exact ⟨u,init.append (.cons run .nil),frame,
    by rw [loFace,if_neg (fun e => eqn e.1)];exact lo,
    by rw [hiFace,if_neg (fun e => eqn e.1)];exact hi⟩

end FixedPoint.Online.Proof.Rational
