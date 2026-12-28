import Machine.FnSuccessor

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

theorem decompose (r₀ x : ℝ) (m : ℕ) (k : ℕ) :
    ∃ i ≤ k, fraction r₀ m k x = half r₀ m ^i * (2^i*x) ∨
      fraction r₀ m k x = half r₀ m ^i * Taylor.P r₀ (-1) (m+6) (1-2^i*x) := by
  induction k generalizing x with
  | zero => exact ⟨0,le_rfl,Or.inl (by simp [fraction])⟩
  | succ k ih =>
    by_cases e : 1/2 ≤ x
    · exact ⟨0,Nat.zero_le _,Or.inr (by rw [fraction,if_pos e];simp)⟩
    obtain ⟨i,h,g⟩ := ih (2*x)
    refine ⟨i+1,by omega,?_⟩
    rw [fraction,if_neg e,pow_succ' (half r₀ m),pow_succ (2:ℝ)]
    rcases g with g|g
    · left;rw [g];simp only [half,mul_assoc]
    · right;rw [g];simp only [half,mul_assoc]

theorem pwWidth {l : ℕ} (h : Budget p X B) (s : Short (B.W l) x) (e : 2 ≤ l) :
    Short (B.W (l+6)) (X.power x) := by
  have fit := Tariff.Finite.fits X
  have fw := h.frac.up (B.mono e)
  have i := shortPow s fit.floor
  unfold Data.power RatGame.pw
  dsimp only
  split
  · exact i.up (B.mono (by omega))
  obtain ⟨j,le,eqn⟩ := decompose (X.p-1-⌊X.p-1⌋₊) x X.Mbits X.Mbits
  have lt := le.trans ((Nat.le_add_right X.Mbits 7).trans fit.depth)
  have pw := (smallPw fw s fit.depth fit.floor lt).up
    (B.mono (show l+4 ≤ l+5 by omega))
  have u := smallUnit s lt
  rcases eqn with eqn|eqn
  · rw [eqn,← mul_assoc];exact shortMul pw (u.up (B.mono (by omega)))
  · rw [eqn,← mul_assoc]
    have arg := shortSub (Bits.one.up (Nat.zero_le _)) u
    exact shortMul pw (shortSeries (fw.up (B.mono (by omega))) arg fit.depth)

theorem runPower {e : E} {l : ℕ} (h : Budget p X B) (c : Constants p X a)
    (base : (val a.mem e:ℝ) = x) (s : Short (B.W l) x) (lower : 2 ≤ l)
    (upper : l+6 ≤ 32) :
    ∃ v, Runs p (Finite.power e) a v ∧ Same a v powerKeys ∧ (num v "pw":ℝ) = X.power x :=
  powerRun c.toParameters.prepared c.integer (sub_nonneg.mpr X.hp.le) base
    (h.frac.up (B.mono lower)) s (Tariff.Finite.fits X).depth (Tariff.Finite.fits X).floor
      (h.cap upper) h.fuel

def gap (X : Data J) (m : u₀.Models st d) (i : (Design.scale X).Mark) :=
  max ((Design.scale X).mark m i-Scale.median m) (Scale.median m-(Design.scale X).next m i)
def spanSize (X : Data J) (m : u₀.Models st d) (i : (Design.scale X).Mark) :=
  (Design.scale X).next m i-(Design.scale X).mark m i
def capVal (X : Data J) (m : u₀.Models st d) (i : (Design.scale X).Mark) :=
  (if X.p-1 = (⌊X.p-1⌋₊:ℝ) then (1/2:ℝ) else 9/16)*X.power (gap X m i)
def penalty (X : Data J) (m : u₀.Models st d) (i : (Design.scale X).Mark) :=
  max (X.power (spanSize X m i)-X.z) 0
def mean (X : Data J) (m : u₀.Models st d) (i : (Design.scale X).Mark) :=
  (u₀.read ((Design.scale X).next m i) - u₀.read ((Design.scale X).mark m i))*penalty X m i

theorem shortMax (a : Short w x) (b : Short w y) : Short w (max x y) := by
  rcases le_total x y with e|e
  · rwa [max_eq_right e]
  · rwa [max_eq_left e]

theorem gapShort (g : Measured X u₀ (B.W 0)) (m : u₀.Models st d) (i : (Design.scale X).Mark) :
    Short (B.W 5) (gap X m i) :=
  shortMax (shortSub (markWidth g m i) ((medianWidth g m).up (B.mono (by decide))))
    (shortSub ((medianWidth g m).up (B.mono (by decide))) (nextWidth g m i))

theorem sizeShort (g : Measured X u₀ (B.W 0)) (m : u₀.Models st d) (i : (Design.scale X).Mark) :
    Short (B.W 5) (spanSize X m i) :=
  shortSub (nextWidth g m i) (markWidth g m i)

theorem penaltyShort (h : Budget p X B) (g : Measured X u₀ (B.W 0))
    (m : u₀.Models st d) (i : (Design.scale X).Mark) :
    Short (B.W 12) (penalty X m i) :=
  shortMax (shortSub (pwWidth h (sizeShort g m i) (by decide)) (h.zeta.up (B.mono (by decide))))
    (Bits.zero.up (Nat.zero_le _))

end FixedPoint.Online.Proof.Rational
