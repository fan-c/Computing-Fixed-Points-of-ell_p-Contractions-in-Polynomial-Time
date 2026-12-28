import Machine.FnSiteInput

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

structure Value (p : Env S) [NeZero p.x.d] (P : Problem (Fin p.x.d)) (level : ℕ)
    (z : Bank (Design.scale (rounded P p.x.snap)) (n+1))
    (k : Fin p.x.d → Fin (scale (rounded P p.x.snap)).N)
    (x : Inner.Key (scale (rounded P p.x.snap)).shape → ℝ) (d : Fin p.x.d) (v : Point S) : Prop where
  point : (cell v "1/point" d.val 0:ℝ) = Games.point (scale (rounded P p.x.snap)) z.view k x d
  narrow : Short ((boardWidth p P level).W 8) (Games.point (scale (rounded P p.x.snap)) z.view k x d)
  entry : ∀ i, let s := scale (rounded P p.x.snap)
    let w := s.shape.φI (cellAt s z.view k d) (sites s z.view k x d) i
    (cell v "2/lambda" d.val (keyPos s.shape i):ℝ) = w ∧ Short ((boardWidth p P level).W 8) w

theorem Value.copy (g : Value p P level z k₁ x₁ d a)
    (pt : cell v "1/point" d.val 0 = cell a "1/point" d.val 0)
    (la : ∀ k, cell v "2/lambda" d.val k = cell a "2/lambda" d.val k) :
    Value p P level z k₁ x₁ d v :=
  ⟨(congrArg Rat.cast pt).trans g.point,g.narrow,
    fun i => ⟨(congrArg Rat.cast (la _)).trans (g.entry i).1,(g.entry i).2⟩⟩

def Uploaded (p : Env S) [NeZero p.x.d] (P : Problem (Fin p.x.d)) (level : ℕ)
    (z : Bank (Design.scale (rounded P p.x.snap)) (n+1))
    (k : Fin p.x.d → Fin (scale (rounded P p.x.snap)).N)
    (x : Inner.Key (scale (rounded P p.x.snap)).shape → ℝ) (d : Fin p.x.d) (v : Point S) :=
  Value p P level z k x d v ∧
    wire v (d.val+1) = Walk.tx (rounded P p.x.snap).bits p.x.snap (cell v "1/point" d.val 0)

structure Asking (p : Env S) [NeZero p.x.d] (P : Problem (Fin p.x.d)) (level : ℕ)
    (z : Bank (Design.scale (rounded P p.x.snap)) (n+1))
    (k : Fin p.x.d → Fin (scale (rounded P p.x.snap)).N)
    (x : Inner.Key (scale (rounded P p.x.snap)).shape → ℝ) (a : Point S) (i : ℕ) (v : Point S) : Prop where
  same : Same a v askNames
  head : wire v 0 = (rounded P p.x.snap).bits
  sent : ∀ d : Fin p.x.d, d.val < i → Uploaded p P level z k x d v

set_option maxHeartbeats 2400000 in
theorem askOne (h : Budget p (rounded P p.x.snap) (boardWidth p P level))
    (rd : Game.Ready z) (hn : n+1 ≤ (rounded P p.x.snap).rounds)
    (avail : Available p (scale (rounded P p.x.snap)) ((boardWidth p P level).W 1))
    (g : Picked p P level z ms q k₁ a) (reply : Center (innerBox p P level z k₁) a.mem.reply x₁)
    (f : Asking p P level z k₁ x₁ a d.val v) :
    ∃ y, Runs p askCmd (v.set "j" d.val) y ∧ Asking p P level z k₁ x₁ a (d.val+1) y := by
  let X := rounded P p.x.snap
  let b := v.set "j" d.val
  have start : Same a b askNames := f.same.set (by decide) _
  obtain ⟨u,rn,fr,pr⟩ := intervalProbe (d:=d) (x₁:=x₁) h rd hn (g.copy start (by decide)) rfl
    (by rw [start.reply];exact reply)
  obtain ⟨w,go,atSite⟩ := findSite pr avail
  have m : Same a w askNames :=
    (start.trans (fr.more (by decide))).trans (atSite.same.more (by decide))
  have entry : Value p P level z k₁ x₁ d w :=
    ⟨atSite.point,pr.widths.point,fun i => ⟨atSite.lambdas i,pr.widths.lambda i⟩⟩
  let y := record w (d.val+1) (Walk.tx X.bits p.x.snap (cell w "1/point" d.val 0))
  have send := sendValue (d:=d) h (g.copy m (by decide)).const
    ((atSite.same.num _ (by decide)).trans pr.axis)
    (by rw [entry.point];exact Games.cube z.view k₁ x₁ d)
    (by rw [entry.point];exact entry.narrow) p.x.snap rfl
  refine ⟨y,rn.cons (go.cons (send.cons Runs.skip)),m.write (by decide) _ _ _,?_,?_⟩
  · unfold y;rw [wire_record,if_neg (by omega)]
    exact (atSite.same.cell "1/wire" (by decide) _ _).trans
      ((fr.cell _ (by decide) _ _).trans f.head)
  intro j lt
  rcases Nat.lt_succ_iff_lt_or_eq.mp lt with e|e
  · have old := f.sent j e
    have eq := atSite.elsewhere j.val e.ne
    have p₀ : cell y "1/point" j.val 0 = cell v "1/point" j.val 0 :=
      eq.1.trans (fr.cell _ (by decide) _ _)
    refine ⟨old.1.copy p₀ (fun i => (eq.2 i).trans (fr.cell _ (by decide) _ _)),?_⟩
    rw [p₀,← old.2]
    unfold y;rw [wire_record,if_neg (by omega)]
    exact (atSite.same.cell "1/wire" (by decide) _ _).trans (fr.cell _ (by decide) _ _)
  have id : j = d := Fin.ext e
  subst j
  exact ⟨entry.copy rfl (fun _ => rfl),by unfold y;rw [wire_record,if_pos rfl];rfl⟩

end FixedPoint.Online.Proof.Rational
