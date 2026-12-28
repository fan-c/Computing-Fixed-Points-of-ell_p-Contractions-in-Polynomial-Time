import Machine.FnBands

noncomputable section
namespace FixedPoint.Online.Proof.Rational
open Bits Cells Selection RatGame
variable {S : Type} {p : Env S} {a v u : Point S} {m n i j k w : ℕ}
  {b : Tariff.Size} {D : Band b} {x y r₀ : ℝ}

open Design
variable {J : Type} [Fintype J] [Nonempty J] {X : Data J} {B : Band (Tariff.Finite.capacity X)}
local instance (s : String) : Decidable (Init.legalName s) := by unfold Init.legalName;infer_instance
local instance (d s : String) : Decidable (Init.other d s) := by unfold Init.other;infer_instance

def bandsKeys := meshKeys ++ ["bands","degree","S","L"]

theorem Bands.copy (g : Bands p X a) (h : Keeps a v bandsKeys) : Bands p X v :=
  ⟨g.toMesh.copy (h.fewer (by decide)),
    (h "bands" (by decide)).trans g.bands,
    (h "degree" (by decide)).trans g.degree,
    (h "S" (by decide)).trans g.basis,
    (h "L" (by decide)).trans g.length⟩

def resolutionCmd := [dl "vbits" (192*(r "d")*(r "d")*(r "L")),
  powInto "R" 2 (ceilE ((r "vbits")/(r "exp"))),
  set "rho" (1/(r "R")),set "N" ((r "L")*(r "R"))]

structure Resolution (p : Env S) (X : Data J) (v : Point S) extends Bands p X v where
  scale : num v "R" = Design.R X
  rho : (num v "rho":ℝ) = (Design.scale X).ρ
  countN : num v "N" = (Design.scale X).N

theorem depthLimit (X : Data J) : Design.depth (Design.V X) (X.p-1) ≤ (Tariff.Finite.capacity X).H :=
  Nat.lt_two_pow_self.le.trans (Tariff.Finite.below (Design.R_size X) (by decide))

theorem Budget.vwidth (b : Budget p X B) : Short (B.W 3) (Design.V X) :=
  shortMul (shortMul (by simpa using shortLit (n:=192) (l:=1) B (by decide))
    (shortPow (b.dim (l:=0)) (le_trans (by decide : 2 ≤ 1024) (Tariff.Finite.capacity X).ample)))
    (shortNat B (lengthLimit X))

set_option maxHeartbeats 1000000 in
theorem resolutionRun (h : Budget p X B) (g : Bands p X a) :
    ∃ v, Front p resolutionCmd a v ∧ Resolution p X v := by
  have fit := Tariff.Finite.fits X
  have e : (val (a.set "logBase" 2).mem (192*r "d"*r "d"*r "L"):ℝ) = Design.V X := by
    change ((192*num a "d"*num a "d"*num a "L":ℚ):ℝ) = _
    simp only [Rat.cast_mul,Rat.cast_ofNat,g.d,g.length,Rat.cast_natCast,pow_two,mul_assoc,Design.V]
  have hv : 0 < Design.V X :=
    mul_pos (mul_pos (by norm_num) (pow_pos (by exact_mod_cast Fintype.card_pos) _)) (Lpos X)
  obtain ⟨u,lg,_,idx,k⟩ := logRun (p:=p) (a:=a) (base:=2) (d:="vbits")
    (goal:=192*r "d"*r "d"*r "L") (by decide) (show ((2:ℚ):ℝ)=2 by norm_num) e g.lim
    (by norm_num) hv (litTwo B) h.vwidth rfl
    (Nat.le_of_succ_le (Tariff.Finite.logInputs X).2) (h.cap (by decide)) h.fuel
  have keep : Keeps a u bandsKeys := Keeps.refl.afterLog k (by decide)
  have c := g.copy keep
  have dep : val (u.set "powerBase" 2).mem (ceilE (r "vbits"/r "exp")) =
      (Design.depth (Design.V X) (X.p-1):ℚ) := by
    change (⌈num u "vbits"/num u "exp"⌉₊:ℚ) = _
    rw [Check.up_cast,Rat.cast_div,c.exp,idx,Rat.cast_natCast];rfl
  obtain ⟨v,run,f,s⟩ := intoRun (p:=p) (a:=u) (z:=2) (e:=ceilE (r "vbits"/r "exp")) (d:="R")
    (by decide) (show ((2:ℚ):ℝ)=2 by norm_num) dep (litTwo B (l:=0))
    (depthLimit X) h.fuel (h.cap (by decide))
  have kp : Keeps a v bandsKeys := keep.afterSame f (by decide)
  have y := g.copy kp
  have r' : num v "R" = Design.R X := by
    apply asNat
    rw [s,Design.R,Nat.cast_pow,Nat.cast_ofNat]
  have er : ((1/num v "R":ℚ):ℝ) = (Design.scale X).ρ := by
    rw [Rat.cast_div,Rat.cast_one,r',Rat.cast_natCast];rfl
  have small : Short (B.W 0) (Design.scale X).ρ := by
    change Short _ (1/(Design.R X:ℝ))
    rw [one_div];exact (shortNat B (Game.rb X)).inv
  have A := store (h.cap (by decide)) small er
  let z := v.set "rho" (1/num v "R")
  have count : val z.mem (r "L"*r "R") = (Design.scale X).N := by
    change num v "L"*num v "R" = _
    rw [y.length,r',← Nat.cast_mul];rfl
  have len : (Design.scale X).N ≤ p.W := (Nat.le_of_succ_le fit.edges).trans h.digit
  exact ⟨z.set "N" (Design.scale X).N,.cons lg (.cons run (.cons (.set rfl A)
    (.cons (.set count (fit_nat (p:=p) len)) .nil))),
    g.copy ((kp.set (s:="rho") (by decide) _).set (by decide) _),r',er,rfl⟩

end FixedPoint.Online.Proof.Rational
