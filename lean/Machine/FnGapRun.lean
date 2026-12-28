import Machine.FnGap

noncomputable section
namespace FixedPoint.Online.Proof.Rational
open Bits Cells Selection RatGame
variable {S : Type} {p : Env S} {a v u : Point S} {m n i j k w : ℕ}
  {b : Tariff.Size} {D : Band b} {x y r₀ : ℝ}

open Design
variable {J : Type} [Fintype J] [Nonempty J] {X : Data J} {B : Band (Tariff.Finite.capacity X)}
local instance (s : String) : Decidable (Init.legalName s) := by unfold Init.legalName;infer_instance
local instance (d s : String) : Decidable (Init.other d s) := by unfold Init.other;infer_instance

theorem gapLoop (h : Budget p X B) (g : Horizon p X a)
    (rem : ℕ) (low : i ≤ layers X) (high : layers X ≤ i+rem) (s : Gaps X a v i) :
    ∃ z, (∀ t, Path p (.iter "k" i rem gapTest gapStep::t) v t z) ∧ Gaps X a z (layers X) := by
  induction rem generalizing i v with
  | zero =>
    rw [show layers X=i by omega]
    exact ⟨v,fun _ => .internal rfl rfl rfl .refl,s⟩
  | succ rem ih =>
    have test : val (push v.mem ⟨"k",0,0,0⟩ i) gapTest = 1 ↔ i < layers X := by
      have e : num v "offset" ≤ 1 ↔ i < layers X := by
        rw [← Rat.cast_le (K:=ℝ),Rat.cast_one,s.value,layerCriterion]
      change (if num v "offset" ≤ 1 then (1:ℚ) else 0) = 1 ↔ _
      rw [← e];simp
    rcases low.eq_or_lt with tie|lt
    · have stop := test.not.mpr (not_lt.mpr tie.ge)
      rw [← tie]
      exact ⟨v,fun _ => .internal (by simp [Point.cursor,step,dispatch,stop]) rfl rfl .refl,s⟩
    have yes := test.mpr lt
    obtain ⟨u,k,f⟩ := gapTick h g s lt
    obtain ⟨y,path,past⟩ := ih (i:=i+1) lt (by omega) f
    exact ⟨y,fun t => .internal (b:=v.set "k" i)
      (by simp [Point.cursor,step,dispatch,yes,Point.set,Point.write]) rfl rfl
      ((k _).join (path t)),past⟩

def gapsCmd := [set "layers" 0,set "offset" (r "tiny"),
  C.loop "k" (r "limit") gapTest gapStep, C.guard (lt 1 (r "offset"))]

structure Layers (p : Env S) (X : Data J) (v : Point S) extends Horizon p X v where
  layers : num v "layers" = Rational.layers X
  offsets : ∀ i, i < Rational.layers X → (cell v "1/gap" i 0:ℝ) = offset X i

theorem gapRun (h : Budget p X B) (g : Horizon p X a) :
    ∃ v, Front p gapsCmd a v ∧ Layers p X v := by
  let v := (a.set "layers" 0).set "offset" (num a "tiny")
  have init : Gaps X a v 0 := by
    exact ⟨((Same.refl _).set (s:="layers") (by decide) _).set (by decide) _,
      by simp [v,Init.read_set],by simp [v,Init.read_set,offset,g.tiny],by simp⟩
  obtain ⟨y,path,f⟩ := gapLoop h g p.K (Nat.zero_le _)
    (by simpa using (layerLimit X).trans h.fuel) init
  have count : ⌊val v.mem (r "limit")⌋₊ = p.K := by
    rw [reg,init.same.num _ (by decide),g.lim,Nat.floor_natCast]
  have loop : Runs p (.loop "k" (r "limit") gapTest gapStep) v y :=
    fun t => .internal (by simp [Point.cursor,step,dispatch,count]) rfl rfl (path t)
  have stop : 1 < num y "offset" := by
    rw [← Rat.cast_lt (K:=ℝ),Rat.cast_one,f.value,← not_le,layerCriterion]
    exact lt_irrefl _
  have endTest : val y.mem (lt 1 (r "offset")) = 1 := by
    change (if 1 < num y "offset" then (1:ℚ) else 0) = _
    rw [if_pos stop]
  have A : bitsOK p.W (num a "tiny") := by
    apply store (h.cap (by decide)) (gapWidth X B (Nat.zero_le _))
    simp [g.tiny,offset]
  exact ⟨y,.cons (.set rfl (fit_zero _)) (.cons (.set rfl A)
    (.cons loop (.cons (.guard endTest) .nil))),g.copy (Keeps.refl.afterSame f.same (by decide)),
    f.count,f.entries⟩

end FixedPoint.Online.Proof.Rational
