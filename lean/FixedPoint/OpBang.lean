import FixedPoint.OpGames

noncomputable section
open Finset
namespace FixedPoint.Tariff.Finite

open Can RatGame
namespace Bang
open Flip
variable {H L : Type} [Fintype H] [Nonempty H] [Fintype L]
  {b : Size} {R S : Ports} {T : ℝ} {ξ : L → H → ℝ}

structure Ready (b : Size) (R : Ports) (T : ℝ) (ξ : L → H → ℝ) where
  rows : Fintype.card L ≤ b.H
  cols : Fintype.card H ≤ b.H
  scale : Can b R 3 T
  table : ∀ i j, ξ i j ∈ₚ R

def maxNorm {x : H → ℝ} (h : Fintype.card H ≤ b.H) (v : ∀ j, x j ∈ₚ R) :
    Can b R 6 (Flip.norm x) := by
  let f := fun j => -|x j|
  have e : Flip.norm x = |x (Scan.minimum f).val| := by
    apply le_antisymm _ (component _ _)
    apply Finset.sup'_le
    intro j _
    exact neg_le_neg_iff.mp ((Scan.minimum_spec f).1 j)
  rw [e]
  exact argmin h f (fun i => (read (v i)).abs.neg) _ (fun i => (read (v i)).abs)

def signsIn (χ : L → Bool) (R : Ports) := ∀ i, flag (χ i = true) ∈ₚ R

variable {χ : L → Bool}

def paidW (t : Ready b R T ξ) (z : signsIn χ R) (j : H) : Can b R 11 (W T ξ χ j) := by
  have f (i) : Can b R 2 (Flip.sign (χ i)) :=
    (read (z i)).test one one.neg
  exact ((numeral 3 (by decide)).mul t.scale).add (total t.rows fun i =>
    (f i).mul ((read (t.table i j)).div (maxNorm t.cols (t.table i))))

def eligible (t : Ready b R T ξ) (z : signsIn χ R) (i : L) :
    Can b R 18 (flag (Eligible T ξ χ i)) := by
  have e (j) := (read (t.table i j)).div (maxNorm t.cols (t.table i))
  have p : Can b R 14 (proj (W T ξ χ) (ξ i)) :=
    total t.cols fun j => (paidW t z j).mul (e j)
  exact (zero.lt (maxNorm t.cols (t.table i))).conj
    (p.abs.le (two.div (numeral 3 (by decide))))

variable [DecidableEq L]

def next (t : Ready b R T ξ) (hc : (Fintype.card L:ℝ) ≤ T) (n : ℕ)
    (z : signsIn (spins hc ξ n).val R) (j : L) :
    Can b R 22 (flag ((spins hc ξ (n+1)).val j = true)) := by
  classical
  let χ := (spins hc ξ n).val
  let p := fun i => decide (Eligible T ξ χ i) = true
  have u (i) : Can b R 18 (flag (p i)) := by simpa [p,χ] using eligible t z i
  apply (existsFlag t.rows u).choose (l:=21)
  · intro yes
    rw [spins]
    dsimp only
    rw [dif_pos yes]
    have f (i : {i // p i}) : Can b R 1 (flag (Flip.flip χ i.val j = true)) := by
      unfold Flip.flip
      split
      · simpa [χ] using ((read (b:=b) (z j)).flip)
      · exact (read (z j)).up (by decide)
    exact (first yes t.rows u (fun i => flag (Flip.flip χ i.val j = true)) f).up (by decide)
  · intro no
    rw [spins]
    dsimp only
    rw [dif_neg no]
    exact (read (z j)).up (by decide)

def iterate {A : Service} (t : ∀ S, R ⊑ₚ S → Ready b S T ξ)
    (hc : (Fintype.card L:ℝ) ≤ T) (n : ℕ) :
    Run b A R ((n+1)*b.H^25) 0 0 (signsIn (spins hc ξ n).val) := by
  induction n with
  | zero =>
    rw [zero_add,one_mul]
    have h (i : L) : Can b R 22 (flag ((spins hc ξ 0).val i = true)) := by
      simpa [spins,flag] using (one (b:=b) (R:=R)).up (l:=22) (by decide)
    exact Run.build (Block.all (t R Widen.id).rows (fun i => (h i).save))
  | succ n ih =>
    rw [Nat.succ_mul]
    exact ih.bind fun S rs z => Run.build (Block.all (t S rs).rows fun i =>
      (next (t _ rs) hc n z i).save)

end Bang
end FixedPoint.Tariff.Finite
