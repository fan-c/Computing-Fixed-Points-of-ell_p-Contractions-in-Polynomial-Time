import Machine.FnRounds

noncomputable section
namespace FixedPoint.Online.Proof.Rational
open Bits Cells Selection RatGame
variable {S : Type} {p : Env S} {a v u : Point S} {m n i j k w : ℕ}
  {b : Tariff.Size} {D : Band b} {x y r₀ : ℝ}

open Design
variable {J : Type} [Fintype J] [Nonempty J] {X : Data J} {B : Band (Tariff.Finite.capacity X)}
local instance (s : String) : Decidable (Init.legalName s) := by unfold Init.legalName;infer_instance
local instance (d s : String) : Decidable (Init.other d s) := by unfold Init.other;infer_instance

def horizonKeys := resolutionKeys ++ ["rounds","hyps","T","flips"]

theorem Horizon.copy (g : Horizon p X a) (h : Keeps a v horizonKeys) : Horizon p X v :=
  ⟨g.toResolution.copy (h.fewer (by decide)),
    (h "rounds" (by decide)).trans g.horizon,
    (h "hyps" (by decide)).trans g.hyps,
    (h "T" (by decide)).trans g.turns,
    (h "flips" (by decide)).trans g.spins⟩

def layers (X : Data J) := Draft.layers (Design.scale X).t (Design.scale X).ρ + 1
def offset (X : Data J) (i : ℕ) := X.t * (1+(Design.scale X).ρ)^i

theorem layerLimit (X : Data J) : layers X ≤ (Tariff.Finite.capacity X).H :=
  (Tariff.Finite.fits X).limits.2

theorem layerCriterion (X : Data J) (i : ℕ) : offset X i ≤ 1 ↔ i < layers X := by
  have t := X.tp
  have hr := (Design.scale X).small
  cases i with
  | zero =>
    rw [offset,pow_zero,mul_one]
    exact iff_of_true X.tu (Nat.zero_lt_succ _)
  | succ i =>
    have a : 1 < offset X (i+1) ↔ layers X ≤ i+1 := by
      change 1 < X.t * (1+(Design.scale X).ρ)^(i+1) ↔
        ⌊Real.logb (1+(Design.scale X).ρ) (1/X.t)⌋₊+1 ≤ i+1
      rw [← Nat.lt_iff_add_one_le,Nat.floor_lt' (by omega : i+1 ≠ 0),
        Real.logb_lt_iff_lt_rpow (lt_add_of_pos_right _ hr) (one_div_pos.mpr t),
        Real.rpow_natCast,div_lt_iff₀ t,mul_comm _ X.t]
    exact not_lt.symm.trans ((not_congr a).trans not_le)

theorem gapWidth (X : Data J) (B : Band (Tariff.Finite.capacity X))
    (lt : i ≤ (Tariff.Finite.capacity X).H) :
    Short (B.W 3) (offset X i) := by
  have r : Short (B.W 0) (Design.scale X).ρ := by
    change Short _ (1/(Design.R X:ℝ))
    rw [one_div];exact (shortNat B (Game.rb X)).inv
  have t : Short (B.W 1) X.t := shortPow
    (by rw [one_div];exact (litTwo B).inv)
    ((Nat.le_add_right _ 7).trans (Tariff.Finite.fits X).depth)
  exact shortMul (t.up (B.mono (by decide))) (shortPow
    (shortAdd (Bits.one.up (Nat.zero_le _)) r) lt)

def layerKeys := ["k","1/gap","layers","offset"]
def gapTest := le (r "offset") 1
def gapStep := block [put "gap" (r "k") (r "offset"),inc "layers" 1,
    set "offset" ((r "offset")*(1+(r "rho")))]

structure Gaps (X : Data J) (a v : Point S) (i : ℕ) : Prop where
  same : Same a v layerKeys
  count : num v "layers" = i
  value : (num v "offset":ℝ) = offset X i
  entries : ∀ j, j < i → (cell v "1/gap" j 0:ℝ) = offset X j

theorem gapTick (h : Budget p X B) (g : Horizon p X a) (s : Gaps X a v i)
    (hi : i < layers X) :
    ∃ z, Runs p gapStep (v.set "k" i) z ∧ Gaps X a z (i+1) := by
  have len := hi.trans_le (layerLimit X)
  let u := (v.set "k" i).write ⟨"1/gap",i,0,0⟩ (num v "offset")
  let y := u.set "layers" (i+1:ℕ)
  let q := num v "offset"*(1+num v "rho")
  have e : (q:ℝ) = offset X (i+1) := by
    unfold q
    rw [Rat.cast_mul,Rat.cast_add,Rat.cast_one,s.value,s.same.num "rho" (by decide),g.rho,
      offset,offset,pow_succ,mul_assoc]
  have A := store (h.cap (by decide)) (gapWidth X B len.le) s.value
  have C := store (h.cap (by decide)) (gapWidth X B len) e
  have count : val u.mem (r "layers"+1) = ((i+1:ℕ):ℚ) := by
    change num v "layers"+1 = _
    rw [s.count,Nat.cast_succ]
  have idx : ⌊val (v.set "k" i).mem (r "k")⌋₊ = i := Nat.floor_natCast _
  refine ⟨y.set "offset" q,.cons (.put idx rfl rfl rfl A)
    (.cons (.set count (fit_nat (p:=p) (Nat.le_trans len h.digit))) (.cons (.set rfl C) .skip)),
    (((s.same.set (s:="k") (by decide) _).write (s:="1/gap") (by decide) _ _ _).set
      (s:="layers") (by decide) _).set (by decide) _,rfl,e,?_⟩
  intro j hj
  by_cases je : j=i
  · subst j;simp [y,u,afterSet,afterWrite,s.value]
  · simp [y,u,afterSet,afterWrite,je,s.entries j (by omega)]

end FixedPoint.Online.Proof.Rational
