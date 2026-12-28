import Machine.FnStartup

noncomputable section
namespace FixedPoint.Online.Proof.Rational
open Bits Cells Selection RatGame
variable {S : Type} {p : Env S} {a v u : Point S} {m n i j k w : ℕ}
  {b : Tariff.Size} {D : Band b} {x y r₀ : ℝ}

open Design
variable {J : Type} [Fintype J] [Nonempty J] {X : Data J} {B : Band (Tariff.Finite.capacity X)}
local instance (s : String) : Decidable (Init.legalName s) := by unfold Init.legalName;infer_instance
local instance (d s : String) : Decidable (Init.other d s) := by unfold Init.other;infer_instance

def first := [
  set "gamma" ((r "eps")/(8*(r "d"))),set "delta" ((r "gamma")*(r "eps")/(1024*(r "d"))),
  powInto "marginPower" ((r "eps")/8) (ceilE (r "p")),
  set "mu" ((r "gamma")/2*(r "marginPower")),set "zeta" ((r "mu")/(8*(r "d"))),
  set "fee" ((r "zeta")/2),set "exp" ((r "p")-1),
  set "integer" (floorE (r "exp")),set "frac" ((r "exp")-(r "integer"))]

structure First (p : Env S) (X : Data J) (v : Point S) extends Seed p X v where
  gamma : (num v "gamma":ℝ) = X.γ
  delta : (num v "delta":ℝ) = X.ρ
  mu : (num v "mu":ℝ) = X.μ
  zeta : (num v "zeta":ℝ) = X.z
  fee : (num v "fee":ℝ) = X.fee
  exp : (num v "exp":ℝ) = X.p-1
  integer : num v "integer" = ⌊X.p-1⌋₊
  frac : (num v "frac":ℝ) = X.p-1-⌊X.p-1⌋₊

set_option maxHeartbeats 1200000 in
theorem firstRun (h : Budget p X B) (g : Seed p X a) :
    ∃ v, Front p first a v ∧ First p X v := by
  let ga := num a "eps"/(8*num a "d")
  let de := ga*num a "eps"/(1024*num a "d")
  let u := (a.set "gamma" ga).set "delta" de
  have e : (ga:ℝ) = X.γ := by
    unfold ga;rw [Rat.cast_div,Rat.cast_mul,g.eps,g.d,Rat.cast_natCast,Rat.cast_ofNat];rfl
  have f : (de:ℝ) = X.ρ := by
    unfold de;rw [Rat.cast_div,Rat.cast_mul,Rat.cast_mul,e,g.eps,g.d,Rat.cast_natCast,
      Rat.cast_ofNat];rfl
  have base : (val u.mem (r "eps"/8):ℝ) = X.ε/8 := by
    change ((num a "eps"/8:ℚ):ℝ) = _
    rw [Rat.cast_div,g.eps,Rat.cast_ofNat]
  have count : val (u.set "powerBase" (val u.mem (r "eps"/8))).mem (ceilE (r "p")) =
      (⌈X.p⌉₊:ℚ) := ceilingEq g.pval
  have fit := Tariff.Finite.fits X
  obtain ⟨v,run,fr,z⟩ := intoRun (a:=u) (z:=r "eps"/8) (e:=ceilE (r "p")) (d:="marginPower")
    (by decide) base count h.raised (Nat.le_of_succ_le fit.exp) h.fuel (h.cap (by decide))
  have seed : Seed p X v := ⟨(fr.num _ (by decide)).trans g.d,
    (congrArg Rat.cast (fr.num _ (by decide))).trans g.pval,
    (congrArg Rat.cast (fr.num _ (by decide))).trans g.eps,
    (fr.num _ (by decide)).trans g.lim,(fr.num _ (by decide)).trans g.snap⟩
  have eg : (num v "gamma":ℝ) = X.γ := by rw [fr.num _ (by decide)];exact e
  have ed : (num v "delta":ℝ) = X.ρ := by rw [fr.num _ (by decide)];exact f
  let m := num v "gamma"/2*num v "marginPower"
  let t := m/(8*num v "d")
  let r' := num v "p"-1
  let k := ⌊X.p-1⌋₊
  let frac := r'-(k:ℚ)
  have em : (m:ℝ) = X.μ := by
    unfold m;rw [Rat.cast_mul,Rat.cast_div,eg,Rat.cast_ofNat,z];rfl
  have et : (t:ℝ) = X.z := by
    unfold t;rw [Rat.cast_div,em,Rat.cast_mul,seed.d,Rat.cast_natCast,Rat.cast_ofNat];rfl
  have fee : ((t/2:ℚ):ℝ) = X.fee := by rw [Rat.cast_div,et,Rat.cast_ofNat];rfl
  have er : (r':ℝ) = X.p-1 := by unfold r';rw [Rat.cast_sub,seed.pval,Rat.cast_one]
  have ek : (⌊r'⌋₊:ℚ) = k := by rw [Check.down_cast,er]
  have ef : (frac:ℝ) = X.p-1-⌊X.p-1⌋₊ := by unfold frac;rw [Rat.cast_sub,er,Rat.cast_natCast]
  let y := (((((v.set "mu" m).set "zeta" t).set "fee" (t/2)).set
    "exp" r').set "integer" k).set "frac" frac
  have steps : Front p first a y := by
    refine .cons (.set rfl (store (h.cap (by decide)) h.gamma e)) ?_
    refine .cons (.set rfl (store (h.cap (by decide)) h.radius f)) (.cons run ?_)
    refine .cons (.set rfl (store (h.cap (by decide)) h.margin em)) ?_
    refine .cons (.set rfl (store (h.cap (by decide)) h.zeta et)) ?_
    refine .cons (.set rfl (store (h.cap (by decide)) h.fee fee)) ?_
    refine .cons (.set rfl (store (h.cap (by decide)) h.exp er)) ?_
    refine .cons (.set ek (fit_nat (p:=p) (fit.floor.trans h.digit))) ?_
    exact .cons (.set rfl (store (h.cap (by decide)) h.frac ef)) .nil
  exact ⟨y,steps,⟨seed.d,seed.pval,seed.eps,seed.lim,seed.snap⟩,eg,ed,em,et,fee,er,rfl,ef⟩

end FixedPoint.Online.Proof.Rational
