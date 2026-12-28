import FixedPoint.OpRelay

noncomputable section
namespace FixedPoint.Review
open Tariff One.Paper RatGame
variable {J : Type} [Fintype J] [Nonempty J] [DecidableEq J]

def route (b : Size) (p : ℝ) : Steps b (Ports.one p) (flag (p=1)) 5 := by
  have v : Steps b (Ports.one p) 1 1 := by
    simpa using (Steps.digit (b:=b) (R:=Ports.one p) 1 (by decide))
  exact Steps.binary .eq (Steps.load ⟨rfl⟩) v

/-- Source arithmetic in addition to the LP and query ledger. The
branch test costs five units under the padded scalar convention. -/
def arithmetic (L : BasicLP) (O : Engine) (u : Mode) (I : Instance J) (a : Answer J) : Prop :=
  if h : I.p = 1 then
    let P := I.signed h
    let b := Signed.capacity P
    let A := Signed.External P u L
    Nonempty (Steps b (Ports.one I.p) (flag (I.p = 1)) 5) ∧ Preserves A ∧
    Nonempty (Run b A (Ports.one I.ε) (b.H^46) a.queries a.programs (fun S => ∀ j, a.x j ∈ₚ S))
  else
    let P := gameData (I.finite h) u
    let s := Design.scale P
    let b := Tariff.Finite.capacity P
    let A := Tariff.Finite.Coarse b P u.transmit O
    Nonempty (Steps b (Ports.one I.p) (flag (I.p = 1)) 5) ∧ Preserves A ∧
    Nonempty (Run b A (Ports.pair I.p I.ε) (b.H^97) (P.rounds*Drive.queries s) (P.rounds*Drive.programs s)
      (fun S => ∀ j, a.x j ∈ₚ S)) ∧
    (b.H^97:ℝ) ≤ P.bound (401*97) ∧
    ((P.rounds*Drive.queries s:ℕ):ℝ) ≤ P.bound 742 ∧
    ((P.rounds*Drive.programs s:ℕ):ℝ) ≤ P.bound 744

theorem run_arithmetic (L : BasicLP) (O : Engine) (u : Mode) (I : Instance J)
    (o : O.rational) (p : I.p ∈ Q) (e : I.ε ∈ Q) (m : RationalMap u I) :
    arithmetic L O u I (run L O u I) := by
  unfold run
  by_cases h : I.p = 1
  · rw [dif_pos h]
    unfold arithmetic
    rw [dif_pos h]
    exact ⟨⟨route _ _⟩,Signed.rational (I.signed h) u L m,⟨Signed.compute u L (I.signed h)⟩⟩
  · rw [dif_neg h]
    unfold arithmetic
    rw [dif_neg h]
    let P := gameData (I.finite h) u
    have d : RationalData P := by
      cases u with
      | exact => exact ⟨p,e,m rfl⟩
      | grid t => exact rounded_data _ p e t
    have eq := original u (I.finite h)
    have s : Ports.pair I.p I.ε = Ports.pair P.p P.ε := by
      unfold P;rw [eq];rfl
    rw [s]
    obtain ⟨t,_,_,a,_,_,b,c,_⟩ := Tariff.Finite.operational O P u.transmit
    exact ⟨⟨route _ _⟩,Tariff.Finite.rational d o u.transmit,t,a,b,c⟩

theorem operational (L : BasicLP) (O : Engine) (u : Mode) (I : Instance J)
    (o : O.rational) (p : I.p ∈ Q) (e : I.ε ∈ Q) (m : RationalMap u I) :
    let a := run L O u I
    InCube a.x ∧ (∀ j, a.x j ∈ Q) ∧ dp I.p (I.F a.x) a.x ≤ I.ε ∧
      limits I a ∧ arithmetic L O u I a := by
  obtain ⟨x,q,r,l⟩ := rational L O u I o p e m
  exact ⟨x,q,r,l,run_arithmetic L O u I o p e m⟩

theorem solution_arithmetic (u : Mode) (I : Instance J)
    (p : I.p ∈ Q) (e : I.ε ∈ Q) (m : RationalMap u I) :
    let B := rational_solver.choose
    let a := solution u I
    InCube a.x ∧ (∀ j, a.x j ∈ Q) ∧ dp I.p (I.F a.x) a.x ≤ I.ε ∧ limits I a ∧
      ordinary B u I a ∧ arithmetic (fromSolver B.oracle.simplex) (bridge B.oracle) u I a := by
  obtain ⟨x,q,r,l,y⟩ := solution_costs u I p e m
  exact ⟨x,q,r,l,y,run_arithmetic _ _ u I
    (bridge_rational (pair_law rational_solver.choose_spec)) p e m⟩

end FixedPoint.Review
