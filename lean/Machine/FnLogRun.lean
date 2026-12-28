import Machine.FnLog

noncomputable section
namespace FixedPoint.Online.Proof.Rational
open Bits Cells Selection RatGame
variable {S : Type} {p : Env S} {a v u : Point S} {m n i j k w : ℕ}
  {b : Tariff.Size} {D : Band b} {x y r₀ : ℝ}

theorem logRun {l : ℕ} {d : String} {base goal : E} (name : Init.legalName d)
    (baseEq : (val a.mem base:ℝ) = x)
    (goalEq : (val (a.set "logBase" (val a.mem base)).mem goal:ℝ) = y)
    (lim : num a "limit" = p.K) (hx : 1 < x) (hy : 0 < y)
    (xw : Short (D.W l) x) (yw : Short (D.W l) y)
    (formula : ⌈Real.logb x y⌉₊ = n) (len : n ≤ b.H)
    (room : D.W (l+1) ≤ p.W) (fuel : b.H ≤ p.K) :
    ∃ v, Runs p (logInto d base goal) a v ∧ (num v "curPow":ℝ) = x^n ∧
      num v d = n ∧ ∀ s, Init.other d s → num v s = num a s := by
  let q := val a.mem base
  let g := val (a.set "logBase" q).mem goal
  have e : (q:ℝ) = x := baseEq
  have f : (g:ℝ) = y := goalEq
  have c := (D.mono (show l ≤ l+1 by omega)).trans room
  have A : bitsOK p.W q := by apply fits _ c;rw [e];exact xw
  have B : bitsOK p.W g := by apply fits _ c;rw [f];exact yw
  have test (i : ℕ) : n ≤ i ↔ g ≤ q^i := by
    rw [← formula,Nat.ceil_le,Real.logb_le_iff_le_rpow hx hy,Real.rpow_natCast,
      ← Rat.cast_le (K:=ℝ),Rat.cast_pow,e,f]
  have ok (i : ℕ) (h : i ≤ n) : bitsOK p.W (q^i) := by
    apply fits _ room
    rw [Rat.cast_pow,e];exact shortPow xw (h.trans len)
  obtain ⟨v,run,z⟩ := computeLog (base:=base) (term:=goal) (a:=a)
    (show val a.mem base = q from rfl) name rfl lim B A test ok (len.trans fuel)
    (len.trans ((D.base _).trans c))
  refine ⟨v,run,?_,z.count,z.same⟩
  rw [z.power,Rat.cast_pow,e]

end FixedPoint.Online.Proof.Rational
