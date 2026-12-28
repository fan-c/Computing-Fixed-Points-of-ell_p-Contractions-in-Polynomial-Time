import FixedPoint.Plan
import FixedPoint.SignedResources

/-! Capacities of the actual LP formats, sign-flip fuel, nested calls and
dense array loops. Each outer slot may start an entire inner run. Each
recovery includes the coordinate-optimisation sweep over the padded rows. -/
noncomputable section
open Finset
namespace FixedPoint
namespace Problem
open EAH
variable {J : Type} [Fintype J] [Nonempty J] (P : Problem J)

def cols := pairVariables (max P.nf P.outerDim) (max P.Nf P.Nc)
def rows := pairConstraints (max P.nf P.outerDim) (max P.Nf P.Nc)

omit [Nonempty J] in
theorem formats {n m : ℕ} (h : n ≤ max P.nf P.outerDim) (k : m ≤ max P.Nf P.Nc) :
    pairVariables n m ≤ P.cols ∧ pairConstraints n m ≤ P.rows ∧
    m ≤ P.cols ∧ Simplex.rows m n ≤ P.rows := by
  unfold cols rows pairVariables pairConstraints Simplex.rows
  omega

theorem lp_size : P.envelope.Fits 368 P.cols ∧ P.envelope.Fits 369 P.rows := by
  have h : P.envelope.Fits 90 (max (P.nf:ℝ) (P.outerDim:ℝ)) :=
    ⟨by positivity,max_le P.dimensions.1.upper P.dimensions.2.upper⟩
  have m : P.envelope.Fits 366 (max (P.Nf:ℝ) (P.Nc:ℝ)) :=
    ⟨by positivity,max_le P.calls_size.1.upper P.calls_size.2.upper⟩
  have a := P.envelope.small (a := 2) (by norm_num) (by norm_num)
  have b := P.envelope.small (a := 3) (by norm_num) (by norm_num)
  have c := P.envelope.small (a := 5) (by norm_num) (by norm_num)
  unfold cols rows pairVariables pairConstraints
  push_cast
  exact ⟨((b.times h).plus m).plus P.envelope.unit,((c.times h).plus (a.times m)).plus a⟩

def recoveries (t : ℕ) := t*((1+P.Nc)+P.Nc*(1+P.Nf))

omit [Nonempty J] in
theorem recovery_formula (t : ℕ) :
    P.recoveries t = t*(1+P.Nc) + t*P.Nc + t*P.Nc*P.Nf := by
  unfold recoveries
  ring

theorem recoveries_size {t : ℕ} (h : t ≤ P.budget) :
    P.envelope.Fits 742 (P.recoveries t) := by
  have e := (P.rounds_size.up P.lift_base).weaken (Nat.cast_nonneg t) (Nat.cast_le.mpr h)
  have f := P.calls_size.1
  have c := P.calls_size.2
  rw [P.recovery_formula]
  push_cast
  exact (((e.times (P.envelope.unit.plus c)).plus (e.times c)).plus
    ((e.times c).times f)).relax (by decide)

def spins := Bang.flipBudget (Fintype.card (Hyp J)) ((Fintype.card J:ℝ)*P.ne)

theorem spin_size : P.envelope.Fits 194 P.spins := by
  have d := P.constants.2.1.up P.lift_base
  have z := P.envelope.small (a := 12) (by norm_num) (by norm_num)
  have c := P.envelope.small (a := 2) (by norm_num) (by norm_num)
  unfold spins Bang.flipBudget Hyp
  rw [Fintype.card_prod,Fintype.card_bool,Nat.cast_mul,Nat.cast_ofNat]
  exact ((z.times (d.times c)).times ((d.times P.ne_size).pow 2)).floor.succ

/-- One width covering all array axes. Does not include the reference
mesh, the unvisited binary tree or a list of products of coordinate cells. -/
def axes := 1 + 2*Fintype.card J + P.H + P.S + P.bisections + P.nc + P.ne + Fintype.card J*P.ne +
  P.budget*P.knots + P.Nf + P.Nc + P.cols + P.rows

theorem axes_size : P.envelope.Fits 370 P.axes := by
  have d := P.constants.2.1.up P.lift_base
  have s := P.S_size.up P.lift_base
  have h := P.H_size.up P.lift_base
  have b := P.bisections_size.up P.lift_base
  have hd := (P.envelope.small (a := 2) (by norm_num) (by norm_num)).times d
  have u := (((((P.envelope.unit.plus hd).plus h).plus s).plus b).plus P.nc_size).plus P.ne_size
  have a := u.plus (d.times P.ne_size)
  have k := P.storage_size
  rw [Nat.cast_mul] at k
  have f := ((a.plus k).plus P.calls_size.1).plus P.calls_size.2
  unfold axes
  push_cast
  exact (f.plus P.lp_size.1).plus P.lp_size.2

/-- Matrix and response slots at each cut, including the final unused
slots on early return. The arithmetic of an LP invocation is charged for
forming its arrays. Solving is a separate oracle call. -/
def cutWork := 64 * P.axes^3
def fineWork := P.cutWork + 64*P.axes*(P.bisections+1)*(P.S+1)^2
def coarseWork := P.cutWork + 64*(P.spins+1)*P.axes^4
def profileWork := 128*P.axes^6

def setup := 512 + 64*(P.axes+P.spins+1)

def arithmetic (t : ℕ) :=
  P.setup + t*P.profileWork + t*P.Nc*P.coarseWork + t*P.Nc*P.Nf*P.fineWork +
    P.recoveries t * Cost.matrix P.cols P.rows

set_option maxRecDepth 6000 in
theorem arithmetic_size {t : ℕ} (h : t ≤ P.budget) :
    P.envelope.Fits 2233 (P.arithmetic t) := by
  have a := P.axes_size
  have c := P.envelope.small (a := 64) (by norm_num) (by norm_num)
  have b := P.envelope.small (a := 128) (by norm_num) (by norm_num)
  have d := P.envelope.small (a := 512) (by norm_num) (by norm_num)
  have d' : P.envelope.Fits 374 P.setup := by
    unfold setup
    push_cast
    exact d.plus (c.times ((a.plus P.spin_size).plus P.envelope.unit))
  have e := (P.rounds_size.up P.lift_base).weaken (Nat.cast_nonneg t) (Nat.cast_le.mpr h)
  have z := e.times P.calls_size.2
  have g := z.times P.calls_size.1
  have cut : P.envelope.Fits 1111 P.cutWork := by
    unfold cutWork
    push_cast
    exact c.times (a.pow 3)
  have fine : P.envelope.Fits 1112 P.fineWork := by
    have l := (P.bisections_size.up P.lift_base).plus P.envelope.unit
    have r := (P.S_size.up P.lift_base).plus P.envelope.unit
    unfold fineWork
    push_cast
    exact cut.plus (((c.times a).times l).times (r.pow 2))
  have coarse : P.envelope.Fits 1677 P.coarseWork := by
    unfold coarseWork
    push_cast
    exact cut.plus ((c.times (P.spin_size.plus P.envelope.unit)).times (a.pow 4))
  have profile : P.envelope.Fits 2221 P.profileWork := by
    unfold profileWork
    push_cast
    exact b.times (a.pow 6)
  have matrix := (P.recoveries_size h).times (Cost.matrix_bound P.lp_size.1 P.lp_size.2)
  unfold arithmetic
  push_cast
  exact (((d'.plus (e.times profile)).plus (z.times coarse)).plus (g.times fine)).plus matrix

end Problem

open EAH
variable {J : Type} [Fintype J] [Nonempty J] [DecidableEq J]

/-- Output of the forward controller and uniform bounds on its padded
resource schedule. The exponent constants here are deliberately loose. -/
theorem finite_resources (O : Oracle) (P : Problem J) :
    let r := finiteRun O P
    InCube r.x ∧ dp P.p (P.F₀ r.x) r.x ≤ P.ε ∧
    (r.queries:ℝ) ≤ P.bound 740 ∧ (r.programs:ℝ) ≤ P.bound 742 ∧
    (P.cols:ℝ) ≤ P.bound 368 ∧ (P.rows:ℝ) ≤ P.bound 369 ∧
    (P.arithmetic r.rounds:ℝ) ≤ P.bound 2233 := by
  obtain ⟨ht,hx,hr,hq⟩ := finite_correct O P
  have qs := (finiteRun O P).q_ok
  rw [← Nat.mul_assoc] at qs
  have ls : (finiteRun O P).programs ≤ P.recoveries (finiteRun O P).rounds := by
    unfold Problem.recoveries
    rw [Nat.add_comm (1+P.Nc)]
    exact (finiteRun O P).l_ok
  exact ⟨hx,hr,(Nat.cast_le.mpr qs).trans hq,(Nat.cast_le.mpr ls).trans
    (P.to_paper (P.recoveries_size ht)),P.to_paper P.lp_size.1,
    P.to_paper P.lp_size.2,P.to_paper (P.arithmetic_size ht)⟩

end FixedPoint
