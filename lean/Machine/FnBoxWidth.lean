import Machine.FnFeatures

noncomputable section
namespace FixedPoint.Online.Proof.Rational
open Bits Cells Selection RatGame
variable {S : Type} {p : Env S} {a v u : Point S} {m n i j k w : ℕ}
  {b : Tariff.Size} {D : Band b} {x y r₀ : ℝ}

open Design
variable {J : Type} [Fintype J] [Nonempty J] {X : Data J} {B : Band (Tariff.Finite.capacity X)}
local instance (s : String) : Decidable (Init.legalName s) := by unfold Init.legalName;infer_instance
local instance (d s : String) : Decidable (Init.other d s) := by unfold Init.other;infer_instance

variable [DecidableEq J] {z₀ : Bank (Design.scale X) (n+1)}

theorem stepWidth {l : ℕ} (B : Band b) (i : ℕ) (lt : l ≤ 104)
    (c : Tariff.Can b (Bits.frame (B.W i)) l x) : Short (B.W (i+1)) x :=
  (Bits.scalar c (Bits.bounded _) (B.base i)).up
    ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.succ_le_succ (b.grow lt)) 2)).trans
      (B.table i))

omit [DecidableEq J] in
theorem loaded (h : Budget p X B) :
    Packed B 1 (Tariff.Finite.Header (Design.scale X)) := by
  let src := Tariff.Ports.pair X.p X.ε
  have a := Tariff.Finite.setup (R:=src) X (.inl ⟨rfl⟩) (.inr ⟨rfl⟩)
  have r : Bits.fits src (B.W 0) := by
    intro x c
    rcases c with ⟨e⟩|⟨e⟩
    · rw [e.down];exact h.power
    · rw [e.down];exact h.eps
  exact Bits.setupBound a r (by decide)

theorem openingSize (h : Budget p X B) (wide : Game.size X ≤ B.W 0) (rd : Game.Ready z₀) :
    Short (B.W 2) X.fee ∧ ∀ i,
      Short (B.W 2) ((z₀.view.box (Design.scale X)).lo i) ∧
      Short (B.W 2) ((z₀.view.box (Design.scale X)).hi i) := by
  have u := Game.restart rd (wide.trans (B.mono (by decide : 0 ≤ 1))) (loaded h)
    (Tariff.Finite.fits X)
  let a := (u (Bits.frame (B.W 1)) (fun e => e)).some
  have fee : Short (B.W 1) X.fee := a.head.fee.down
  refine ⟨fee.up (B.mono (by decide)),fun i => ?_⟩
  have d := Tariff.Finite.boxes a i.1 i.2
  exact ⟨stepWidth B 1 (by decide) d.1,stepWidth B 1 (by decide) d.2⟩

end FixedPoint.Online.Proof.Rational
