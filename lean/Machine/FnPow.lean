import Machine.FnBase

noncomputable section
namespace FixedPoint.Online.Proof.Rational
open Bits Cells Selection RatGame
variable {S : Type} {p : Env S} {a v u : Point S} {m n i j k w : ℕ}
  {b : Tariff.Size} {D : Band b} {x y r₀ : ℝ}

def intoKeys (d : String) := ["powerBase","powerExp",d,"powerStep"]

theorem intoRun {z e : E} {d : String} {l : ℕ}
    (fresh : d ≠ "powerBase" ∧ d ≠ "powerExp" ∧ d ≠ "powerStep")
    (base : (val a.mem z:ℝ) = x)
    (exponent : val (a.set "powerBase" (val a.mem z)).mem e = n)
    (width : Short (D.W l) x) (h : n ≤ b.H) (fuel : b.H ≤ p.K) (room : D.W (l+1) ≤ p.W) :
    ∃ v, Runs p (powInto d z e) a v ∧ Same a v (intoKeys d) ∧ (num v d:ℝ) = x^n := by
  let q := val a.mem z
  let v := ((a.set "powerBase" q).set "powerExp" n).set d 1
  have s : Short (D.W l) q := base.symm ▸ width
  have f := fresh.1.symm
  have g := fresh.2.1.symm
  let R (i : ℕ) (u : Point S) := Same a u (intoKeys d) ∧ num u "powerBase" = q ∧ num u d = q^i
  have init : R 0 v := by
    refine ⟨(((Same.refl a).set (s:="powerBase") (by simp [intoKeys]) _).set
      (s:="powerExp") (by simp [intoKeys]) _).set (by simp [intoKeys]) _,?_,?_⟩ <;>
      simp [v,Init.read_set,f]
  have len : ⌊val v.mem (r "powerExp")⌋₊ = n := by
    rw [reg];simp [v,Init.read_set,g]
  have oneStep (i) (hi : i < n) (u : Point S) (pre : R i u) :
      ∃ t, Runs p (set d (r d*r "powerBase")) (u.set "powerStep" i) t ∧ R (i+1) t := by
    have value : val (u.set "powerStep" i).mem (r d*r "powerBase") = q^(i+1) := by
      change num (u.set "powerStep" i) d * num u "powerBase" = _
      rw [Init.read_set,if_neg fresh.2.2,pre.2.2,pre.2.1,pow_succ]
    have small : bitsOK p.W (q^(i+1)) := by
      apply fits _ room
      rw [Rat.cast_pow];exact shortPow s (hi.trans_le h)
    refine ⟨_,Runs.set value small,(pre.1.set (s:="powerStep") (by simp [intoKeys]) _).set
      (by simp [intoKeys]) _,?_,?_⟩ <;> simp [Init.read_set,f,pre.2.1]
  obtain ⟨u,body,fr,_,res⟩ := iterate (p:=p) (s:="powerStep") (R:=R) len (h.trans fuel) init oneStep
  have first : Runs p (set "powerBase" z) a (a.set "powerBase" q) :=
    .set rfl (fits s ((D.mono (by omega)).trans room))
  have second : Runs p (set "powerExp" e) (a.set "powerBase" q)
      ((a.set "powerBase" q).set "powerExp" n) :=
    .set exponent (fit_nat (p:=p) (h.trans ((D.base _).trans room)))
  refine ⟨u,first.cons (second.cons (.cons (.set rfl (fit_one _)) (body.cons Runs.skip))),fr,?_⟩
  rw [res,Rat.cast_pow,show (q:ℝ)=x from base]

end FixedPoint.Online.Proof.Rational
