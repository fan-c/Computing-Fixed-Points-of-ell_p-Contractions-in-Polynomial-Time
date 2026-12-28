import Machine.FnRecount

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

open Check Finset
variable {c₀ : (boxGame p P level z).Cert} {l : Hyp (Fin p.x.d)}

variable {r₀' : List ℚ} {i₀ : View.Coord (scale (rounded P p.x.snap))}

open Slices
variable {d : Fin p.x.d} {e : (scale (rounded P p.x.snap)).Edge}
  {t : z.view.Ticket (scale (rounded P p.x.snap))}

variable {i : Fin ms.length} {s : Bool}

set_option maxHeartbeats 2400000 in
theorem updateAll (h : Budget p (rounded P p.x.snap) (boardWidth p P level))
    (hn : n+1 ≤ (rounded P p.x.snap).rounds) (g : Ledger p P level z ms r₀' c₀ l a)
    (pick : Pick.Minimum c₀ l) :
    ∃ v, Runs p Finite.update a v ∧
      Axes p P level n (z.fixedAdvance hn (slack _) (Pick.ticket c₀ l pick)) v := by
  let X := rounded P p.x.snap
  let t := Pick.ticket c₀ l pick
  let I (k : ℕ) (u : Point S) := Same a u changeKeys ∧
    (∀ d : Fin p.x.d, d.val < k → Axis u d.val (t.fixed_push d)) ∧
    (∀ d : Fin p.x.d, k ≤ d.val → Axis u d.val (z.axis d))
  have start := g.report.book.base.full.1.1
  have init : I 0 a := ⟨.refl _,by simp,fun d _ => start.data d⟩
  have body (i : ℕ) (hi : i < p.x.d) (v : Point S) (pre : I i v) :
      ∃ y, Runs p axisChange (v.set "j" i) y ∧ I (i+1) y := by
    let d : Fin p.x.d := ⟨i,hi⟩
    have f : Same v (v.set "j" i) ["j"] := (Same.refl _).set (by decide) _
    have fr : Same a (v.set "j" i) changeKeys := pre.1.set (by decide) _
    have old := measured hn g.report.ready (gameSize (p:=p) P level) d
    have after := pushSize hn g.report.ready t level d
    obtain ⟨u,go,wall,next⟩ := changeAxis h g old pick after fr rfl
      ((pre.2.2 d le_rfl).frame f (by decide))
    refine ⟨u,go,fr.trans wall.same,?_,?_⟩
    · intro e le
      rcases (Nat.le_of_lt_succ le).eq_or_lt with eq|lt
      · have : e = d := Fin.ext eq
        subst e;exact next
      exact ((pre.2.1 e lt).frame f (by decide)).keep wall lt.ne
    intro e le
    exact ((pre.2.2 e (by omega)).frame f (by decide)).keep wall (show e.val ≠ i by omega)
  obtain ⟨y,run,fr,done,_⟩ := iterate (s:="j") (R:=I) (dimension start.constants)
    (axisRoom h) init body
  refine ⟨y,run,g.constants fr,⟨(fr.num _ (by decide)).trans start.table.half,?_,start.table.bits⟩,
    fun d => done d d.isLt⟩
  intro D t
  unfold Selection.left Selection.right
  rw [fr.cell "1/startOf" (by decide),fr.cell "1/endOf" (by decide)]
  exact start.table.edges D t

theorem reward (h : Budget p (rounded P p.x.snap) (boardWidth p P level))
    (hn : n+1 ≤ (rounded P p.x.snap).rounds) (g : AfterChoice p P level z t a) :
    ∃ v, Runs p Finite.update a v ∧ Axes p P level n (z.fixedAdvance hn (slack _) t) v := by
  obtain ⟨ms,r,c,l,pick,report,rfl,win,nu,posterior⟩ := g
  exact updateAll h hn ⟨report,win,nu.trans (normalizerEq report.final pick).symm,posterior⟩ pick

end FixedPoint.Online.Proof.Rational
