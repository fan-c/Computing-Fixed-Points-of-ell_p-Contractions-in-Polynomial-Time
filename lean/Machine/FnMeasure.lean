import Machine.FnThreshold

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

structure Evaluated (p : Env S) [NeZero p.x.d] (P : Problem (Fin p.x.d)) (level : ℕ)
    (z : Bank (Design.scale (rounded P p.x.snap)) (n+1))
    (ms : List (boxGame p P level z).M) (q : View.Key (scale (rounded P p.x.snap)) → ℝ)
    (k : Fin p.x.d → Fin (scale (rounded P p.x.snap)).N)
    (ts : List (innerBox p P level z k).M)
    (x : Inner.Key (scale (rounded P p.x.snap)).shape → ℝ) (v : Point S) : Prop where
  pre : Located p P level z ms q k ts x v
  stored : ∀ j : Fin p.x.d,
    (cell v "1/G" j.val 0:ℝ) = Gval (p:=p) (rounded P p.x.snap) z.view k x j

set_option maxHeartbeats 2000000 in
theorem readAnswer {l : List ℚ} (h : Budget p (rounded P p.x.snap) (boardWidth p P level))
    (g : Located p P level z ms q k₁ ts x₁ v)
    (len : l.length = p.x.d) (eq : vector p.x.d l = point (scale (rounded P p.x.snap)) z.view k₁ x₁)
    (heap : a.mem.heap = v.mem.heap)
    (rep : vector p.x.d a.mem.reply = (rounded P p.x.snap).O
      (point (scale (rounded P p.x.snap)) z.view k₁ x₁)) :
    ∃ u, Front p Games.measure a u ∧ u.backend = a.backend ∧ u.past = a.past ∧
      EvalData (p:=p) (P:=P) (w:=z.view) (k:=k₁) x₁ l u ∧ Evaluated p P level z ms q k₁ ts x₁ u := by
  have here := g.heap heap.symm
  have init : Scoring p P level z k₁ x₁ a 0 (a.set "score" 0) :=
    ⟨(Same.refl _).set (by decide) _,by rw [partialFirst];exact Rat.cast_zero,by simp⟩
  have cnt := dimension (here.copy init.same (by decide)).const
  obtain ⟨w,loop,f⟩ := iterate (p:=p) (s:="j") (R:=Scoring p P level z k₁ x₁ a) cnt
    (axisRoom h) init (fun i lt _ r => scoreOne (d:=⟨i,lt⟩) h here rep r)
  obtain ⟨u,go,fr,te⟩ := thresholdRun h (here.copy f.same (by decide)).const
  have c := (here.copy f.same (by decide)).copy fr (by decide)
  refine ⟨u,.cons (.set rfl (fit_zero _)) (.cons loop go),fr.state.trans f.same.state,
    fr.past.trans f.same.past,⟨?_,c.onPoint len eq,?_,te⟩,c,?_⟩
  · rw [reg,c.const.d,Fintype.card_fin]
  · rw [reg,fr.num _ (by decide),f.score,partialLast (fun d => d.isLt)];rfl
  intro d
  rw [fr.cell _ (by decide)];exact f.stored d d.isLt

end FixedPoint.Online.Proof.Rational
