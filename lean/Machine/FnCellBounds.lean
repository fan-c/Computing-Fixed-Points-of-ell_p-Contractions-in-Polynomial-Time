import Machine.FnKnots

noncomputable section
namespace FixedPoint.Online.Proof.Rational
open Bits Cells Selection RatGame
variable {S : Type} {p : Env S} {a v u : Point S} {m n i j k w : ℕ}
  {b : Tariff.Size} {D : Band b} {x y r₀ : ℝ}

open Design
variable {J : Type} [Fintype J] [Nonempty J] {X : Data J} {B : Band (Tariff.Finite.capacity X)}
local instance (s : String) : Decidable (Init.legalName s) := by unfold Init.legalName;infer_instance
local instance (d s : String) : Decidable (Init.other d s) := by unfold Init.other;infer_instance

open Slices
variable {u₀ : Profile} {st : FixedPoint.State J} {d : J}

variable {t : (Design.scale X).Mark} {q : ℕ}

theorem shortClean (g : Short w x) : Short w (cleanMark x) := by
  unfold cleanMark;split
  · exact g
  · exact Bits.zero.up (Nat.zero_le _)

theorem markWidth (g : Measured X u₀ (B.W 0)) (m : u₀.Models st d) (i : (Design.scale X).Mark) :
    Short (B.W 4) ((Design.scale X).mark m i) := by
  have med := medianWidth g m
  have md := med.up (B.mono (by decide : 0 ≤ 3))
  rcases i with e|(_|⟨_|_,k⟩)
  · obtain ⟨inside,eqn⟩ := coarseFacts X m e
    have on : On (Game.base X) (st.cdf d (coarseRaw X m e)) := by
      rw [eqn];exact Game.base_coarse X _
    exact shortClean ((g.inverse m _ inside on).up (B.mono (by decide)))
  · exact shortClean (med.up (B.mono (by decide)))
  · exact shortClean (shortSub md (gapWidth X B (k.isLt.le.trans (layerLimit X))))
  · exact shortClean (shortAdd md (gapWidth X B (k.isLt.le.trans (layerLimit X))))

theorem nextWidth (g : Measured X u₀ (B.W 0)) (m : u₀.Models st d) (i : (Design.scale X).Mark) :
    Short (B.W 4) ((Design.scale X).next m i) := by
  unfold Scale.next
  dsimp only
  split
  · exact markWidth g m _
  · exact Bits.one.up (Nat.zero_le _)

theorem boundNext (X : Data J) (m : u₀.Models st d) (i : (Design.scale X).Mark)
    (e : x ≤ 1) (upper : ∀ k, (Design.scale X).mark m i < (Design.scale X).mark m k →
      x ≤ (Design.scale X).mark m k) : x ≤ (Design.scale X).next m i := by
  unfold Scale.next
  dsimp only
  split
  · exact upper _ (by assumption)
  · exact e

theorem markPos (t : (Design.scale X).Mark) :
    (Design.scale X).markNumber t < marks X := ((Design.scale X).markAddress t).isLt

theorem markAt (X : Data J) {i : ℕ} (h : i < marks X) :
    ∃ t, (Design.scale X).markNumber t = i := by
  let s := Design.scale X
  refine ⟨s.markOrder.symm ⟨i,h⟩,?_⟩
  change (s.markOrder (s.markOrder.symm ⟨i,h⟩)).val = i
  rw [Equiv.apply_symm_apply]

def nextKeys := ["z","startCell","endCell"]
def compareMark := lt (r "startCell") (Finite.mark (r "j") (r "z"))
def replaceEnd := set "endCell" (lo (r "endCell") (Finite.mark (r "j") (r "z")))
def scanEnd := onlyIf compareMark replaceEnd

structure Candidate (X : Data J) (m : u₀.Models st d) (t : (Design.scale X).Mark)
    (a : Point S) (i : ℕ) (v : Point S) : Prop where
  same : Same a v nextKeys
  first : (num v "startCell":ℝ) = (Design.scale X).mark m t
  low : (Design.scale X).next m t ≤ (num v "endCell":ℝ)
  last : (num v "endCell":ℝ) ≤ 1
  above : ∀ k, (Design.scale X).markNumber k < i →
    (Design.scale X).mark m t < (Design.scale X).mark m k →
      (num v "endCell":ℝ) ≤ (Design.scale X).mark m k

end FixedPoint.Online.Proof.Rational
