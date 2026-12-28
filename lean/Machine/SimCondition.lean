import Machine.SimOuter

noncomputable section
namespace FixedPoint.Online.Proof.Games
open RatGame Dialog EAH
open Finset
namespace Pick
open RatGame.View
variable {J : Type} [Fintype J] [Nonempty J] [DecidableEq J]
  {P : Data J} {s : Scale (P.p-1) P.z} {b : FixedPoint.State J} {w : View b}

def labels (z : w.Played s) := z.μ.onSupport.marginal (fun i => (z.ms i.val).label)

def cost (z : w.Played s) (l : Hyp J) :=
  let ms := fun i : z.μ.Support => z.ms i.val
  let μ := z.μ.onSupport.given (fun i => (ms i).label) l
  let corner := (w.block s l).corner (fun a => μ.avg (fun i => w.axisSlope s (ms i) a))
  μ.avg (fun i => w.payoff s (ms i) corner)

def Minimum (z : w.Played s) (l : Hyp J) :=
  0 < (labels z).w l ∧ ∀ i, 0 < (labels z).w i → cost z l ≤ cost z i

/-- Every minimizing positive label, in particular the first in the
controller's order, suffices for the payoff bound. -/
def ticket (z : w.Played s) (l : Hyp J) (pick : Minimum z l) : w.Ticket s := by
  classical
  let ms := fun i : z.μ.Support => z.ms i.val
  let label := fun i => (ms i).label
  let π := z.μ.onSupport.marginal label
  let laws := z.μ.onSupport.given label
  let g := fun i => w.axisSlope s (ms i)
  let corner := fun l => (w.block s l).corner (fun a => (laws l).avg (fun i => g i a))
  let x : View.Key s → ℝ := fun i => corner i.1 i.2
  have hx : (w.box s).inside x := fun i =>
    (w.block s i.1).corner_mem (fun a => (w.limits s _ a).2.1) _ i.2
  let cost := fun l => (laws l).avg (fun i => w.payoff s (ms i) (corner l))
  have he : π.avg cost ≤ 2*P.fee := by
    have a := (z.μ.sum_support (fun i => (w.rows s).u (z.ms i) x)).le.trans (z.bound x hx)
    have e := z.μ.onSupport.factor label
      (fun p => w.payoff s (ms p.2) (corner p.1))
    rw [joint_avg] at e
    apply le_trans (le_of_eq e) _
    apply le_trans _ a
    apply z.μ.onSupport.mono
    intro i
    rw [utility]
    exact le_rfl
  have choice : cost l ≤ 2*P.fee := by
    obtain ⟨i,hi,h⟩ := π.exists_le cost
    exact (pick.2 i hi).trans (h.trans he)
  let μ := laws l
  have small : Fintype.card μ.Support ≤ Fintype.card z.μ.Support :=
    Fintype.card_le_of_injective Subtype.val Subtype.val_injective
  refine ⟨μ.Support,l,μ.onSupport,fun i => (ms i.val).index,fun i => (ms i.val).info,
    small.trans z.sparse,fun q hq => ?_⟩
  have u := (w.block s l).maximum μ g q hq
  have r : μ.avg (fun i => w.payoff s (ms i) q) ≤ cost l := by
    unfold cost
    simp only [expand,Law.add]
    exact add_le_add u le_rfl
  exact (μ.sum_support (fun i => w.payoff s (ms i) q)).le.trans (r.trans choice)

end Pick

open Online.Finite (selected slope offset flatten posterior label)
def search : List C := [
  set "haveWinner" 0,
  times "u" (r "hyps") (block [
    set "prob" 0,set "worst" 0,
    times "a" (r "numOuter") (block [
      inc "prob" (selected (r "a")),inc "worst" (selected (r "a")*offset (r "a"))]),
    onlyIf (lt 0 (r "prob")) (block [
      times "j" (r "d") (times "c" (r "marks") (times "f" (r "S") (block [
        set "aggregate" 0,
        times "a" (r "numOuter") (inc "aggregate" (selected (r "a")*slope (r "a") (flatten (r "j") (r "c") (r "f")))),
        inc "worst" (hi ((r "aggregate")*at₃ "low" (r "u") (r "j") (r "c")) ((r "aggregate")*at₃ "high" (r "u") (r "j") (r "c")))]))),
      onlyIf (either (eq (r "haveWinner") 0) (lt ((r "worst")/(r "prob")) (r "best"))) (block [
        set "winner" (r "u"),set "den" (r "prob"),set "best" ((r "worst")/(r "prob")),set "haveWinner" 1])])])]
def normalize : List C := [set "nu" ((r "mu")/2),
  times "a" (r "numOuter") (block [
    put "posterior" (r "a") (ans (1+(r "a"))*eq (label (r "a")) (r "winner")/(r "den")),
    inc "nu" (posterior (r "a")*offset (r "a"))])]
def posNu := lt 0 (r "nu")
variable {S : Type} {p : Env S} [NeZero p.x.d]
  {P : Problem (Fin p.x.d)}
variable {s : Scale ((rounded P p.x.snap).p-1) (rounded P p.x.snap).z} {b : FixedPoint.State (Fin p.x.d)}
  {w : View b} {B : Board s} {k : Fin p.x.d → Fin s.N}

structure Choice (w : View b) (z : w.Played s)
    (a : Point S) (after : w.Ticket s → Point S → Prop) : Prop where
  searched : ∃ u l, Front p search a u ∧
    (val u.mem (r "haveWinner") = 1 ↔ ∃ i, 0 < (Pick.labels z).w i) ∧
    (val u.mem (r "haveWinner") = 1 → Pick.Minimum z l) ∧
    (∀ h : Pick.Minimum z l, ∃ v, Front p normalize u v ∧
      (val v.mem (r "nu"):ℝ) = (Pick.ticket z l h).ν ∧ after (Pick.ticket z l h) v)

theorem condition {z : w.Played s} {a : Point S} {after : w.Ticket s → Point S → Prop}
    (work : Choice (p:=p) (P:=P) w z a after) :
    ∃ y v, Runs p Online.Finite.condition a v ∧ after y v := by
  obtain ⟨u,l,scan,guard,chosen,finish⟩ := work.searched
  obtain ⟨i,hi,_⟩ := (Pick.labels z).exists_le (fun _ => 0)
  have g := guard.mpr ⟨i,hi⟩
  obtain ⟨v,n,ν,ready⟩ := finish (chosen g)
  have h : val v.mem posNu = 1 := by
    have gt : 0 < val v.mem (r "nu") := by
      have r := (Pick.ticket z l (chosen g)).denom
      rw [← ν] at r
      exact_mod_cast r
    change (if (0:ℚ) < val v.mem (r "nu") then (1:ℚ) else 0) = 1
    simp [gt]
  have done : Front p (search ++ [.guard (r "haveWinner")] ++ normalize ++ [.guard posNu]) a v :=
    ((scan.append (.cons (.guard g) .nil)).append n).append (.cons (.guard h) .nil)
  exact ⟨_,v,done.blockRun,ready⟩

end FixedPoint.Online.Proof.Games
