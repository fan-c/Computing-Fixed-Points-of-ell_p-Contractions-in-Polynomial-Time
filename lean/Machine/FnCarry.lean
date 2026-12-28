import Machine.FnMargin

noncomputable section
namespace FixedPoint.Online.Proof.Rational
open Bits Cells Selection RatGame
variable {S : Type} {p : Env S} {a v u : Point S} {m n i j k w : ℕ}
  {b : Tariff.Size} {D : Band b} {x y r₀ : ℝ}

open Design
variable {J : Type} [Fintype J] [Nonempty J] {X : Data J} {B : Band (Tariff.Finite.capacity X)}
local instance (s : String) : Decidable (Init.legalName s) := by unfold Init.legalName;infer_instance
local instance (d s : String) : Decidable (Init.other d s) := by unfold Init.other;infer_instance

def Keeps (a v : Point S) (keys : List String) :=
  ∀ s ∈ keys, num v s = num a s

variable {keys : List String}

theorem Keeps.refl : Keeps a a keys := fun _ _ => rfl

theorem Keeps.set {s : String} (h : Keeps a u keys) (fresh : s ∉ keys) (q : ℚ) :
    Keeps a (u.set s q) keys := by
  intro t e
  rw [Init.read_set,if_neg (show t ≠ s by rintro rfl;contradiction),h t e]

theorem Keeps.afterSame {changes : List String} (h : Keeps a u keys)
    (f : Same u v changes) (clean : ∀ s ∈ keys, s ∉ changes) : Keeps a v keys :=
  fun s e => (f.num s (clean s e)).trans (h s e)

theorem Keeps.afterLog {d : String} (h : Keeps a u keys)
    (f : ∀ s, Init.other d s → num v s = num u s) (clean : ∀ s ∈ keys, Init.other d s) :
    Keeps a v keys := fun s e => (f s (clean s e)).trans (h s e)

theorem Keeps.fewer {ks : List String} (h : Keeps a u keys) (sub : ∀ s ∈ ks, s ∈ keys) :
    Keeps a u ks := fun s e => h s (sub s e)

def firstKeys := ["d","p","eps","limit","snap","gamma","delta","mu","zeta","fee","exp","integer","frac"]

omit [Nonempty J] in
theorem First.copy (g : First p X a) (h : Keeps a v firstKeys) : First p X v :=
  ⟨⟨
    (h "d" (by decide)).trans g.d,
    (congrArg Rat.cast (h "p" (by decide))).trans g.pval,
    (congrArg Rat.cast (h "eps" (by decide))).trans g.eps,
    (h "limit" (by decide)).trans g.lim,
    (h "snap" (by decide)).trans g.snap⟩,
    (congrArg Rat.cast (h "gamma" (by decide))).trans g.gamma,
    (congrArg Rat.cast (h "delta" (by decide))).trans g.delta,
    (congrArg Rat.cast (h "mu" (by decide))).trans g.mu,
    (congrArg Rat.cast (h "zeta" (by decide))).trans g.zeta,
    (congrArg Rat.cast (h "fee" (by decide))).trans g.fee,
    (congrArg Rat.cast (h "exp" (by decide))).trans g.exp,
    (h "integer" (by decide)).trans g.integer,
    (congrArg Rat.cast (h "frac" (by decide))).trans g.frac⟩

theorem accLimit (X : Data J) : Params.degree X.fee+1 ≤ (Tariff.Finite.capacity X).H :=
  Tariff.Finite.below ((fee_size X).degree.succ.up X.lift_base) (by decide)

theorem radiusLimit (X : Data J) : Params.degree X.ρ+1 ≤ (Tariff.Finite.capacity X).H :=
  Tariff.Finite.below (X.rho_size.degree.succ.up X.lift_base) (by decide)

def gridCmd := [dl "B" (16*(r "d")*(r "d")/(r "mu")),set "grid" (r "curPow"),
  dl "acc" (1/(r "fee")),set "M" (ceilE ((r "acc")/(r "exp")))]

structure Grid (p : Env S) (X : Data J) (v : Point S) extends First p X v where
  precision : num v "B" = X.bits
  grid : (num v "grid":ℝ) = 2^X.bits
  count : num v "M" = X.Mbits

set_option maxHeartbeats 1100000 in
theorem gridRun (h : Budget p X B) (g : First p X a) :
    ∃ v, Front p gridCmd a v ∧ Grid p X v := by
  have fit := Tariff.Finite.fits X
  have two {l : ℕ} : Short (B.W l) (2:ℝ) := by simpa using shortLit (n:=2) (l:=l) B (by decide)
  have e : (val (a.set "logBase" 2).mem (16*r "d"*r "d"/r "mu"):ℝ) =
      16*(Fintype.card J:ℝ)^2/X.μ := by
    change ((16*num a "d"*num a "d"/num a "mu":ℚ):ℝ) = _
    simp only [Rat.cast_div,Rat.cast_mul,Rat.cast_ofNat,g.d,g.mu,Rat.cast_natCast,pow_two,mul_assoc]
  obtain ⟨u,log1,pow,idx,k⟩ := logRun (p:=p) (a:=a) (base:=2) (d:="B")
    (goal:=16*r "d"*r "d"/r "mu") (n:=X.bits) (by decide)
    (show ((2:ℚ):ℝ)=2 by norm_num) e g.lim (by norm_num)
    (div_pos (mul_pos (by norm_num) (by positivity)) X.mu_pos)
    two h.bitGoal rfl (Nat.le_of_succ_le fit.bits) (h.cap (by decide)) h.fuel
  let z := u.set "grid" (num u "curPow")
  have A := store (h.cap (by decide)) (shortPow (two (l:=0)) (Nat.le_of_succ_le fit.bits)) pow
  have first : Keeps a z firstKeys :=
    (Keeps.refl.afterLog k (by decide)).set (by decide) _
  have t := g.copy first
  have f : (val (z.set "logBase" 2).mem (1/r "fee"):ℝ) = 1/X.fee := by
    change ((1/num z "fee":ℚ):ℝ) = _
    rw [Rat.cast_div,Rat.cast_one,t.fee]
  obtain ⟨v,log2,_,acc,y⟩ := logRun (p:=p) (a:=z) (base:=2) (d:="acc") (goal:=1/r "fee")
    (n:=Params.degree X.fee) (by decide) (show ((2:ℚ):ℝ)=2 by norm_num) f t.lim (by norm_num)
    (one_div_pos.mpr X.fp) two (show Short (B.W 6) (1/X.fee) by rw [one_div];exact h.fee.inv)
    rfl (Nat.le_of_succ_le (accLimit X)) (h.cap (by decide)) h.fuel
  have exp : (num v "exp":ℝ) = X.p-1 := by rw [y _ (by decide),t.exp]
  have count : val v.mem (ceilE (r "acc"/r "exp")) = (X.Mbits:ℚ) := by
    change (⌈num v "acc"/num v "exp"⌉₊:ℚ) = _
    rw [Check.up_cast,Rat.cast_div,exp,acc,Rat.cast_natCast];rfl
  have limit : X.Mbits ≤ p.W := (le_trans (by omega : X.Mbits ≤ X.Mbits+7) fit.depth).trans h.digit
  refine ⟨v.set "M" X.Mbits,.cons log1 (.cons (.set rfl A)
    (.cons log2 (.cons (.set count (fit_nat (p:=p) limit)) .nil))),
    g.copy ((first.afterLog y (by decide)).set (by decide) _),?_,?_,rfl⟩
  · exact (y "B" (by decide)).trans idx
  · exact (congrArg Rat.cast (y "grid" (by decide))).trans pow

end FixedPoint.Online.Proof.Rational
