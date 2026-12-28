import Machine.NumCloud

noncomputable section
namespace FixedPoint.Online.Proof.Walk
open Cells Selection Bits
variable {S : Type} {p : Env S} {a : Point S} {n w k : ℕ} {q : ℚ}

def momentKeys := ["exponent","powerBase","powerExp","moment","powerStep"]
def multStep := set "moment" (r "moment"*r "powerBase")
def absPower := powInto "moment" (r "q") (mag (r "exponent"))
def invertPower := onlyIf (lt (r "exponent") 0) (set "moment" (1/r "moment"))

theorem magnitude (a : Point S) :
    val a.mem (mag (r "exponent")) = |num a "exponent"| := by
  change max (num a "exponent") (0-num a "exponent") = _
  rw [zero_sub,abs_eq_max_neg]

theorem absPower_run (base : num a "q" = q) (exponent : |num a "exponent"| = n)
    (short : Short w q) (fuel : n ≤ p.K) (count : n ≤ p.W)
    (cap : w ≤ p.W) (room : w*n ≤ p.W) :
    ∃ b, Runs p absPower a b ∧ Same a b ["powerBase","powerExp","moment","powerStep"] ∧
      num b "moment" = q^n := by
  let names := ["powerBase","powerExp","moment","powerStep"]
  let v := ((a.set "powerBase" q).set "powerExp" n).set "moment" 1
  let R (i : ℕ) (u : Point S) := Same a u names ∧ num u "powerBase" = q ∧ num u "moment" = q^i
  have init : R 0 v :=
    ⟨(((Same.refl a).set (s:="powerBase") (by decide) _).set
      (s:="powerExp") (by decide) _).set (by decide) _,rfl,by rw [pow_zero];rfl⟩
  have len : ⌊val v.mem (r "powerExp")⌋₊ = n := Nat.floor_natCast _
  have oneStep (i) (hi : i < n) (u : Point S) (pre : R i u) :
      ∃ t, Runs p multStep (u.set "powerStep" i) t ∧ R (i+1) t := by
    have value : val (u.set "powerStep" i).mem (r "moment"*r "powerBase") = q^(i+1) := by
      change num u "moment"*num u "powerBase" = _
      rw [pre.2.2,pre.2.1,pow_succ]
    have small : bitsOK p.W (q^(i+1)) := by
      apply fits _ ((Nat.mul_le_mul_left w hi).trans room)
      rw [Rat.cast_pow];exact short.pow _
    exact ⟨_,Runs.set value small, (pre.1.set (s:="powerStep") (by decide) _).set (by decide) _,
      pre.2.1,rfl⟩
  obtain ⟨u,body,fr,_,res⟩ := iterate (p:=p) (s:="powerStep") (R:=R) len fuel init oneStep
  have first : Runs p (set "powerBase" (r "q")) a (a.set "powerBase" q) :=
    .set base (fits short cap)
  have second : Runs p (set "powerExp" (mag (r "exponent"))) (a.set "powerBase" q)
      ((a.set "powerBase" q).set "powerExp" n) := by
    refine .set ?_ (fit_nat (p:=p) count)
    rw [magnitude];exact exponent
  exact ⟨u,first.cons (second.cons (.cons (.set rfl (fit_one _)) (body.cons Runs.skip))),fr,res⟩

theorem shortIntPower {x : ℝ} {e : ℤ} (h : Short w x) (small : e.natAbs ≤ k) :
    Short (w*k) (x^e) := by
  cases e with
  | ofNat n => simpa using (h.pow n).up (Nat.mul_le_mul_left w small)
  | negSucc n =>
    rw [zpow_negSucc]
    exact ((h.pow (n+1)).up (Nat.mul_le_mul_left w small)).inv

theorem moment_run {expr : E} {e : ℤ} {x : ℝ}
    (base : (num a "q":ℝ) = x) (exponent : (val a.mem expr:ℝ) = e)
    (short : Short w x) (small : e.natAbs ≤ k)
    (fuel : k ≤ p.K) (count : k ≤ p.W) (cap : w ≤ p.W) (room : w*k ≤ p.W) :
    ∃ b, Runs p (Signed.signedPower expr) a b ∧ Same a b momentKeys ∧
      (num b "moment":ℝ) = x^e := by
  let z := a.set "exponent" (val a.mem expr)
  have fit : bitsOK p.W (val a.mem expr) := by
    apply fits _ count
    rw [exponent]
    refine shortInt ⟨e,rfl⟩ ?_
    rw [← Int.cast_abs,← Int.cast_natAbs]
    exact le_trans (Nat.cast_le.mpr small) (bitNat _)
  have absEq : |num z "exponent"| = (e.natAbs:ℚ) := by
    apply Rat.cast_injective (α:=ℝ)
    rw [Rat.cast_abs,Rat.cast_natCast,Int.cast_natAbs,Int.cast_abs]
    exact congrArg abs exponent
  have qb : Short w (num a "q") := base.symm ▸ short
  obtain ⟨u,h,f,m⟩ := absPower_run (a:=z) (show num z "q" = num a "q" from rfl) absEq
    qb (small.trans fuel) (small.trans count) cap ((Nat.mul_le_mul_left w small).trans room)
  have same : Same a u momentKeys :=
    ((Same.refl _).set (s:="exponent") (by decide) _).trans (f.more (by decide))
  have eU : (num u "exponent":ℝ) = e := by rw [f.num _ (by decide)];exact exponent
  have sign : val u.mem (lt (r "exponent") 0) = 1 ↔ e < 0 := by
    have r : num u "exponent" < 0 ↔ e < 0 := by
      rw [← Rat.cast_lt (K:=ℝ),eU,Rat.cast_zero,Int.cast_lt_zero]
    change (if num u "exponent" < 0 then (1:ℚ) else 0) = 1 ↔ _
    simp [r]
  have first : Runs p (set "exponent" expr) a z := .set rfl fit
  have pow : (num u "moment":ℝ) = x^e.natAbs := by rw [m,Rat.cast_pow,base]
  by_cases neg : e < 0
  · let d := 1 / num u "moment"
    have out : (d:ℝ) = x^e := by
      have ee : - (e.natAbs:ℤ) = e := by omega
      unfold d
      rw [Rat.cast_div,Rat.cast_one,pow,one_div,← zpow_natCast,← zpow_neg,ee]
    have ok : bitsOK p.W d := by
      apply fits _ room
      rw [out];exact shortIntPower short small
    have inv : Runs p invertPower u (u.set "moment" d) :=
      ifYes (sign.mpr neg) (.set rfl ok)
    exact ⟨_,first.cons (h.cons (inv.cons .skip)),same.set (by decide) _,out⟩
  have st : Runs p invertPower u u := ifNo (sign.not.mpr neg)
  refine ⟨_,first.cons (h.cons (st.cons .skip)),same,?_⟩
  rw [pow,← zpow_natCast,show (e.natAbs:ℤ) = e by omega]

end FixedPoint.Online.Proof.Walk
