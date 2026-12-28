import Machine.FnLogRun

noncomputable section
namespace FixedPoint.Online.Proof.Rational
open Bits Cells Selection RatGame
variable {S : Type} {p : Env S} {a v u : Point S} {m n i j k w : ℕ}
  {b : Tariff.Size} {D : Band b} {x y r₀ : ℝ}

open Design
variable {J : Type} [Fintype J] [Nonempty J] {X : Data J} {B : Band (Tariff.Finite.capacity X)}
local instance (s : String) : Decidable (Init.legalName s) := by unfold Init.legalName;infer_instance
local instance (d s : String) : Decidable (Init.other d s) := by unfold Init.other;infer_instance

theorem store {q : ℚ} {l : ℕ} (room : D.W l ≤ p.W)
    (s : Short (D.W l) x) (e : (q:ℝ) = x) : bitsOK p.W q := by
  apply fits _ room;rw [e];exact s

theorem asNat {q : ℚ} (e : (q:ℝ) = n) : q = n := by
  apply Rat.cast_injective (α:=ℝ);rw [Rat.cast_natCast,e]

theorem ceilingEq {q : ℚ} (e : (q:ℝ) = x) : (⌈q⌉₊:ℚ) = (⌈x⌉₊:ℚ) := by
  rw [Check.up_cast,e]

theorem shortDiv {l : ℕ} (d : Short (D.W l) x) (e : Short (D.W l) y) :
    Short (D.W (l+1)) (x/y) := (d.div e).up (le_trans (by omega) (enlarge D l))

theorem shortSub {l : ℕ} (d : Short (D.W l) x) (e : Short (D.W l) y) :
    Short (D.W (l+1)) (x-y) := (d.sub e).up (le_trans (by omega) (enlarge D l))

structure Budget (p : Env S) (X : Data J) (B : Band (Tariff.Finite.capacity X)) : Prop where
  room : B.W 32 ≤ p.W
  fuel : (Tariff.Finite.capacity X).H ≤ p.K
  power : Short (B.W 0) X.p
  eps : Short (B.W 0) X.ε

omit [Nonempty J] in
theorem Budget.cap (b : Budget p X B) {i : ℕ} (e : i ≤ 32) :
    B.W i ≤ p.W := (B.mono e).trans b.room

omit [Nonempty J] in
theorem Budget.digit (b : Budget p X B) :
    (Tariff.Finite.capacity X).H ≤ p.W := (B.base _).trans b.room

theorem Budget.dim (_b : Budget p X B) {l : ℕ} :
    Short (B.W l) (Fintype.card J) :=
  shortNat B (Tariff.Finite.fits X).dim

theorem Budget.gamma (b : Budget p X B) : Short (B.W 2) X.γ :=
  shortDiv (b.eps.up (B.mono (by decide : 0 ≤ 1)))
    (shortMul (by simpa using shortLit (n:=8) (l:=0) B (by decide)) b.dim)

theorem Budget.radius (b : Budget p X B) : Short (B.W 4) X.ρ :=
  shortDiv (shortMul b.gamma (b.eps.up (B.mono (by decide))))
    (shortMul (by simpa using shortLit (n:=1024) (l:=2) B (by decide)) b.dim)

omit [Nonempty J] in
theorem Budget.raised (b : Budget p X B) : Short (B.W 1) (X.ε/8) :=
  shortDiv b.eps (by simpa using shortLit (n:=8) (l:=0) B (by decide))

theorem Budget.margin (b : Budget p X B) : Short (B.W 4) X.μ :=
  shortMul (shortDiv b.gamma (by simpa using shortLit (n:=2) (l:=2) B (by decide)))
    ((shortPow b.raised (Nat.le_of_succ_le (Tariff.Finite.fits X).exp)).up (B.mono (by decide)))

theorem Budget.zeta (b : Budget p X B) : Short (B.W 5) X.z :=
  shortDiv b.margin ((shortMul
    (by simpa using shortLit (n:=8) (l:=0) B (by decide)) b.dim).up (B.mono (by decide)))

theorem Budget.fee (b : Budget p X B) : Short (B.W 6) X.fee :=
  shortDiv b.zeta (by simpa using shortLit (n:=2) (l:=5) B (by decide))

omit [Nonempty J] in
theorem Budget.exp (b : Budget p X B) : Short (B.W 1) (X.p-1) :=
  shortSub b.power (Bits.one.up (Nat.zero_le _))

theorem Budget.frac (b : Budget p X B) : Short (B.W 2) (X.p-1-⌊X.p-1⌋₊) :=
  shortSub b.exp (shortNat B (Tariff.Finite.fits X).floor)

theorem Budget.bitGoal (b : Budget p X B) : Short (B.W 5) (16*(Fintype.card J:ℝ)^2/X.μ) :=
  shortDiv ((shortMul (by simpa using shortLit (n:=16) (l:=1) B (by decide))
    (shortPow (b.dim (l:=0)) (le_trans (by decide : 2 ≤ 1024) (Tariff.Finite.capacity X).ample))).up
      (B.mono (by decide))) b.margin

structure Seed (p : Env S) (X : Data J) (a : Point S) : Prop where
  d : num a "d" = Fintype.card J
  pval : (num a "p":ℝ) = X.p
  eps : (num a "eps":ℝ) = X.ε
  lim : num a "limit" = p.K
  snap : num a "snap" = if p.x.snap then 1 else 0

theorem budgetFrom [NeZero p.x.d] {P : Problem (Fin p.x.d)} {level : ℕ}
    (size : Games.Fits p P level) (hp : (p.x.p:ℝ) = P.p) (he : (p.x.eps:ℝ) = P.ε) :
    Budget p (rounded P p.x.snap) (EndFinite.band P (digits p.x) level p.x.snap) := by
  let X := rounded P p.x.snap
  let D := EndFinite.band P (digits p.x) level p.x.snap
  have i : digits p.x ≤ D.W 0 := (Nat.le_add_right _ (Game.size X)).trans Bits.seed
  refine ⟨(le_max_right _ _).trans size.2,(messages _).1.trans ((le_max_left _ _).trans size.1),
    ?_,?_⟩
  · change Short (D.W 0) P.p;rw [← hp];exact (repr_size _).1.up i
  · change Short (D.W 0) P.ε;rw [← he];exact (repr_size _).2.up i

theorem initialSeed [NeZero p.x.d] {P : Problem (Fin p.x.d)}
    (hp : (p.x.p:ℝ) = P.p) (he : (p.x.eps:ℝ) = P.ε) (z : S) :
    Seed p (rounded P p.x.snap) (Proof.seed p z) := by
  refine ⟨?_,hp,he,rfl,?_⟩
  · rw [Fintype.card_fin];rfl
  · rfl

end FixedPoint.Online.Proof.Rational
