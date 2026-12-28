import Machine.FnFine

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

def cleanMark (x : ℝ) := if 0 ≤ x ∧ x < 1 then x else 0

structure RawWrite (a v : Point S) (j i : ℕ) (x : ℝ) : Prop where
  frame : Same a v ["2/mark"]
  keep : ∀ l k, l ≠ j ∨ k ≠ i → cell v "2/mark" l k = cell a "2/mark" l k
  value : (cell v "2/mark" j i:ℝ) = cleanMark x

theorem rawWrite {idx e : E} (axis : num a "j" = j) (index : val a.mem idx = i)
    (value : (val a.mem e:ℝ) = x) (ok : Short w x) (room : w ≤ p.W) :
    ∃ v, Runs p (Finite.rawMark idx e) a v ∧ RawWrite a v j i x := by
  let q := val a.mem e
  let c := both (le 0 e) (lt e 1)
  have test : val a.mem c = 1 ↔ 0 ≤ x ∧ x < 1 := by
    change (if (if 0 ≤ q then (1:ℚ) else 0) = 1 ∧ (if q < 1 then (1:ℚ) else 0) = 1
      then (1:ℚ) else 0) = 1 ↔ _
    have y : (q:ℝ) = x := value
    rw [← y];simp
    intro _;rw [← Rat.cast_lt (K:=ℝ),Rat.cast_one]
  have r₁ : ⌊val a.mem (r "j")⌋₊ = j := by rw [reg,axis,Nat.floor_natCast]
  have r₂ : ⌊val a.mem idx⌋₊ = i := by rw [index,Nat.floor_natCast]
  have save (t : ℚ) (r : (t:ℝ) = cleanMark x) :
      RawWrite a (a.write ⟨"2/mark",j,i,0⟩ t) j i x := by
    refine ⟨(Same.refl _).write (by decide) _ _ _,?_,?_⟩
    · rintro l k (h|h) <;> simp [afterWrite,h]
    · simpa [afterWrite] using r
  by_cases h : 0 ≤ x ∧ x < 1
  · have yes := test.mpr h
    have small : bitsOK p.W q := by apply fits _ room;rw [show (q:ℝ)=x from value];exact ok
    have run : Runs p (put₂ "mark" (r "j") idx e) a (a.write ⟨"2/mark",j,i,0⟩ q) :=
      .put r₁ r₂ rfl rfl small
    exact ⟨_,fun _ => .internal (by simp [Point.cursor,step,dispatch,Finite.rawMark,
      show val a.mem (both (le 0 e) (lt e 1)) = 1 from yes]) rfl rfl (run _),
      save q (by rw [cleanMark,if_pos h];exact value)⟩
  have no := test.not.mpr h
  have run : Runs p (put₂ "mark" (r "j") idx 0) a (a.write ⟨"2/mark",j,i,0⟩ 0) :=
    .put r₁ r₂ rfl rfl (fit_zero _)
  exact ⟨_,fun _ => .internal (by simp [Point.cursor,step,dispatch,Finite.rawMark,
    show val a.mem (both (le 0 e) (lt e 1)) ≠ 1 from no]) rfl rfl (run _),
    save 0 (by rw [cleanMark,if_neg h,Rat.cast_zero])⟩

theorem coarseCount (X : Data J) : ⌈1/(Design.scale X).ρ⌉₊ = Design.R X := by
  change ⌈1/(1/(Design.R X:ℝ))⌉₊ = _
  rw [one_div,one_div,inv_inv,Nat.ceil_natCast]

theorem medianWidth (g : Measured X u₀ w) (m : u₀.Models st d) : Short w (Scale.median m) :=
  g.inverse m _ m.median.property.1 (by rw [Scale.median,m.median.property.2];exact Game.base_median X)

end FixedPoint.Online.Proof.Rational
