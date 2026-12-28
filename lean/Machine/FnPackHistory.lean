import Machine.FnPackStep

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

theorem snocForall {α : Type} (l : List α) (m : α) (R : ℕ → α → Prop)
    (old : ∀ i : Fin l.length, R i.val (l.get i)) (next : R l.length m)
    (i : Fin (l++[m]).length) : R i.val ((l++[m]).get i) := by
  rw [List.get_eq_getElem]
  by_cases e : i.val < l.length
  · rw [List.getElem_append_left e];exact old ⟨i.val,e⟩
  have hi := i.isLt
  simp only [List.length_append,List.length_singleton] at hi
  rw [List.getElem_append_right (by omega)]
  have eq : i.val = l.length := by omega
  simpa only [eq,Nat.sub_self,List.getElem_cons_zero] using next

set_option maxHeartbeats 1800000 in
theorem historyStep (h : Budget p (rounded P p.x.snap) (boardWidth p P level))
    (g : Evaluated p P level z ms q k₁ ts x₁ a)
    (f : Packing p P level z k₁ x₁ ts.length a p.x.d v)
    (miss : ¬ (rounded P p.x.snap).test (point (scale (rounded P p.x.snap)) z.view k₁ x₁)) :
    let m := sample z.view (gameBoard p P level) k₁ x₁ miss
    let y := v.set "numInner" (ts.length+1:ℕ)
    Runs p (inc "numInner" 1) v y ∧ Trials p P level z ms q k₁ (ts++[m]) y := by
  intro m y
  let X := rounded P p.x.snap
  let G := innerBox p P level z k₁
  have fit : ts.length+1 ≤ p.W := Nat.le_trans g.pre.count (G.steps.trans h.digit)
  have count : val v.mem (r "numInner"+1) = ((ts.length+1:ℕ):ℚ) := by
    change num v "numInner"+1 = _
    rw [f.same.num _ (by decide),g.pre.trials.count,Nat.cast_add,Nat.cast_one]
  have fr : Same a y ("numInner"::packNames) := (f.same.more (by decide)).set (by decide) _
  refine ⟨.set count (fit_nat fit),g.pre.trials.base.copy fr (by decide),?_,?_⟩
  · simp only [List.length_append,List.length_singleton];rfl
  let R := fun i (x : G.M) => ∀ d : Fin p.x.d,
    (cell v "2/face" i d.val:ℝ) = normalPart (X:=X) z.view k₁ x.x x.g d ∧
      Short ((boardWidth p P level).W 10) (cell v "2/face" i d.val)
  refine snocForall ts m R ?_ ?_
  · intro i d
    change (cell v "2/face" i.val d.val:ℝ) = _ ∧ Short _ _
    rw [f.old _ i.isLt];exact g.pre.trials.rows i d
  intro d
  have eq := (f.rows d d.isLt).1
  refine ⟨eq,?_⟩
  rw [eq];exact (g.face h d).narrow.up ((boardWidth p P level).mono (by decide))

end FixedPoint.Online.Proof.Rational
