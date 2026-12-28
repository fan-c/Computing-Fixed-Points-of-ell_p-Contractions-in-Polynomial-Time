import Machine.FnResolution

noncomputable section
namespace FixedPoint.Online.Proof.Rational
open Bits Cells Selection RatGame
variable {S : Type} {p : Env S} {a v u : Point S} {m n i j k w : ℕ}
  {b : Tariff.Size} {D : Band b} {x y r₀ : ℝ}

open Design
variable {J : Type} [Fintype J] [Nonempty J] {X : Data J} {B : Band (Tariff.Finite.capacity X)}
local instance (s : String) : Decidable (Init.legalName s) := by unfold Init.legalName;infer_instance
local instance (d s : String) : Decidable (Init.other d s) := by unfold Init.other;infer_instance

def resolutionKeys := bandsKeys ++ ["R","rho","N"]

theorem Resolution.copy (g : Resolution p X a) (h : Keeps a v resolutionKeys) : Resolution p X v :=
  ⟨g.toBands.copy (h.fewer (by decide)),
    (h "R" (by decide)).trans g.scale,
    (congrArg Rat.cast (h "rho" (by decide))).trans g.rho,
    (h "N" (by decide)).trans g.countN⟩

def roundsCmd := [dl "radBits" (1/(r "delta")),set "rounds" (64*(r "d")*(r "radBits")+1),
  set "hyps" (2*(r "d")),set "T" ((r "d")*((r "N")-1)),
  set "flips" (9*(r "hyps")*(r "T")*(r "T")+1)]

def turns (X : Data J) := Fintype.card J*((Design.scale X).N-1)
def spins (X : Data J) := RatGame.Flip.flipBudget (Fintype.card (Hyp J)) (View.T (Design.scale X))

theorem turns_eq (X : Data J) : View.T (Design.scale X) = turns X := by
  rw [View.T,turns,Nat.cast_mul]

theorem spins_eq (X : Data J) : spins X = 9*Fintype.card (Hyp J)*turns X^2+1 := by
  rw [spins,Flip.flipBudget,turns_eq,← Nat.cast_pow,← Nat.cast_ofNat (n:=9),← Nat.cast_mul,
    ← Nat.cast_mul,Nat.floor_natCast]

omit [Nonempty J] in
theorem hypotheses (J : Type) [Fintype J] : Fintype.card (Hyp J) = 2*Fintype.card J := by
  unfold Hyp;rw [Fintype.card_prod,Fintype.card_bool,mul_comm]

structure Horizon (p : Env S) (X : Data J) (v : Point S) extends Resolution p X v where
  horizon : num v "rounds" = X.rounds
  hyps : num v "hyps" = Fintype.card (Hyp J)
  turns : num v "T" = Rational.turns X
  spins : num v "flips" = Rational.spins X

set_option maxHeartbeats 1200000 in
theorem roundsRun (h : Budget p X B) (g : Resolution p X a) :
    ∃ v, Front p roundsCmd a v ∧ Horizon p X v := by
  have fit := Tariff.Finite.fits X
  have e : (val (a.set "logBase" 2).mem (1/r "delta"):ℝ) = 1/X.ρ := by
    change ((1/num a "delta":ℚ):ℝ) = _
    rw [Rat.cast_div,Rat.cast_one,g.delta]
  obtain ⟨u,lg,_,idx,k⟩ := logRun (p:=p) (a:=a) (base:=2) (d:="radBits") (goal:=1/r "delta")
    (n:=Params.degree X.ρ) (by decide) (show ((2:ℚ):ℝ)=2 by norm_num) e g.lim
    (by norm_num) (one_div_pos.mpr X.rho_pos) (litTwo B)
    (show Short (B.W 4) (1/X.ρ) by rw [one_div];exact h.radius.inv)
    rfl (Nat.le_of_succ_le (radiusLimit X)) (h.cap (by decide)) h.fuel
  have keep : Keeps a u resolutionKeys := Keeps.refl.afterLog k (by decide)
  have c := g.copy keep
  have rd : val u.mem (64*r "d"*r "radBits"+1) = X.rounds := by
    change 64*num u "d"*num u "radBits"+1 = _
    rw [idx,c.d,Data.rounds];push_cast;rfl
  let v := u.set "rounds" X.rounds
  let z := v.set "hyps" (Fintype.card (Hyp J))
  let y := z.set "T" (turns X)
  have hy : val v.mem (2*r "d") = Fintype.card (Hyp J) := by
    change 2*num u "d" = _
    rw [c.d,hypotheses];push_cast;rfl
  have tt : val z.mem (r "d"*(r "N"-1)) = turns X := by
    change num u "d"*(num u "N"-1) = _
    rw [c.d,c.countN,turns,Nat.cast_mul,Nat.cast_sub (Design.scale X).pos,Nat.cast_one]
  have fs : val y.mem (9*r "hyps"*r "T"*r "T"+1) = spins X := by
    change 9*(Fintype.card (Hyp J):ℚ)*turns X*turns X+1 = _
    rw [spins_eq];push_cast;ring
  have bound : Fintype.card (Hyp J) ≤ p.W := by rw [hypotheses];exact fit.d.trans h.digit
  have out := (((keep.set (s:="rounds") (by decide) X.rounds).set (s:="hyps") (by decide)
    (Fintype.card (Hyp J))).set (s:="T") (by decide) (turns X)).set (s:="flips") (by decide) (spins X)
  exact ⟨y.set "flips" (spins X),.cons lg (.cons (.set rd (fit_nat (p:=p) (fit.ticks.trans h.digit)))
    (.cons (.set hy (fit_nat (p:=p) bound)) (.cons (.set tt (fit_nat (p:=p) (fit.bang.trans h.digit)))
    (.cons (.set fs (fit_nat (p:=p) (fit.flips.trans h.digit))) .nil)))),g.copy out,rfl,rfl,rfl,rfl⟩

end FixedPoint.Online.Proof.Rational
