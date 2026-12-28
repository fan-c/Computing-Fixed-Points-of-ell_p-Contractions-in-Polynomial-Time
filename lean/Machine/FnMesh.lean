import Machine.FnSeriesSeed

noncomputable section
namespace FixedPoint.Online.Proof.Rational
open Bits Cells Selection RatGame
variable {S : Type} {p : Env S} {a v u : Point S} {m n i j k w : ℕ}
  {b : Tariff.Size} {D : Band b} {x y r₀ : ℝ}

open Design
variable {J : Type} [Fintype J] [Nonempty J] {X : Data J} {B : Band (Tariff.Finite.capacity X)}
local instance (s : String) : Decidable (Init.legalName s) := by unfold Init.legalName;infer_instance
local instance (d s : String) : Decidable (Init.other d s) := by unfold Init.other;infer_instance

def parametersKeys := gridKeys ++ ["tiny","halfSeries"]

omit [Nonempty J] in
theorem Parameters.copy (g : Parameters p X a) (h : Keeps a v parametersKeys) : Parameters p X v :=
  ⟨g.toGrid.copy (h.fewer (by decide)),
    (congrArg Rat.cast (h "tiny" (by decide))).trans g.tiny,
    (congrArg Rat.cast (h "halfSeries" (by decide))).trans g.halfValue⟩

def meshCmd := [dl "meshDepth" (4*(r "p")/(r "zeta")),
  set "depth" (ceilE ((r "meshDepth")/lo 1 (r "exp"))),
  powInto "sites" 2 (r "depth"),set "mesh" (1/(r "sites")),
  set "q" (1+1/(4*(r "p")))]

structure Mesh (p : Env S) (X : Data J) (v : Point S) extends Parameters p X v where
  depth : num v "depth" = Design.bits X
  sites : (num v "sites":ℝ) = 2^Design.bits X
  mesh : (num v "mesh":ℝ) = Design.h X
  ratio : (num v "q":ℝ) = Design.q X

theorem litTwo (B : Band b) {l : ℕ} : Short (B.W l) (2:ℝ) := by
  simpa using shortLit (n:=2) (l:=l) B (by decide)

theorem litFour (B : Band b) {l : ℕ} : Short (B.W l) (4:ℝ) := by
  simpa using shortLit (n:=4) (l:=l) B (by decide)

theorem Budget.scaleV (b : Budget p X B) : Short (B.W 6) (Design.scaleV X) :=
  shortDiv ((shortMul (litFour B) b.power).up (B.mono (by decide))) b.zeta

omit [Nonempty J] in
theorem Budget.ratio (b : Budget p X B) : Short (B.W 2) (Design.q X) := by
  unfold q;rw [one_div];exact shortAdd (Bits.one.up (Nat.zero_le _))
    (shortMul (litFour B) b.power).inv

theorem meshBound (X : Data J) (B : Band (Tariff.Finite.capacity X)) :
    Short (B.W 1) ((2:ℝ)^Design.bits X) :=
  shortPow (litTwo B) (Nat.le_of_succ_le (Tariff.Finite.fits X).search)

set_option maxHeartbeats 1000000 in
theorem meshRun (h : Budget p X B) (g : Parameters p X a) :
    ∃ v, Front p meshCmd a v ∧ Mesh p X v := by
  have fit := Tariff.Finite.fits X
  have e : (val (a.set "logBase" 2).mem (4*r "p"/r "zeta"):ℝ) = scaleV X := by
    change ((4*num a "p"/num a "zeta":ℚ):ℝ) = _
    rw [Rat.cast_div,Rat.cast_mul,g.pval,g.zeta,Rat.cast_ofNat];rfl
  obtain ⟨u,lg,_,idx,k⟩ := logRun (p:=p) (a:=a) (base:=2) (d:="meshDepth")
    (goal:=4*r "p"/r "zeta") (by decide) (show ((2:ℚ):ℝ)=2 by norm_num) e g.lim
    (by norm_num) (zero_lt_one.trans (vpos X)) (litTwo B) h.scaleV rfl
    (Nat.le_of_succ_le (Tariff.Finite.logInputs X).1) (h.cap (by decide)) h.fuel
  have keep : Keeps a u parametersKeys := Keeps.refl.afterLog k (by decide)
  have c := g.copy keep
  have dep : val u.mem (ceilE (r "meshDepth"/lo 1 (r "exp"))) = (Design.bits X:ℚ) := by
    change (⌈num u "meshDepth"/min 1 (num u "exp")⌉₊:ℚ) = _
    rw [Check.up_cast,Rat.cast_div,Rat.cast_min,Rat.cast_one,c.exp,idx,Rat.cast_natCast];rfl
  let z := u.set "depth" (Design.bits X)
  have len : Design.bits X ≤ (Tariff.Finite.capacity X).H := Nat.le_of_succ_le fit.search
  obtain ⟨v,run,f,s⟩ := intoRun (p:=p) (a:=z) (z:=2) (e:=r "depth") (d:="sites")
    (n:=Design.bits X) (by decide) (show ((2:ℚ):ℝ)=2 by norm_num) rfl (litTwo B (l:=0))
    len h.fuel (h.cap (by decide))
  have kp : Keeps a v parametersKeys := (keep.set (s:="depth") (by decide) _).afterSame f (by decide)
  have y := g.copy kp
  let m := 1/num v "sites"
  let r' := 1+1/(4*num v "p")
  have em : (m:ℝ) = 1/(2:ℝ)^Design.bits X := by unfold m;rw [Rat.cast_div,Rat.cast_one,s]
  have er : (r':ℝ) = q X := by
    unfold r';rw [Rat.cast_add,Rat.cast_one,Rat.cast_div,Rat.cast_one,Rat.cast_mul,
      Rat.cast_ofNat,y.pval];rfl
  have A := store (h.cap (by decide)) (show Short (B.W 1) (1/(2:ℝ)^Design.bits X) by
    rw [one_div];exact (meshBound X B).inv) em
  have C := store (h.cap (by decide)) h.ratio er
  refine ⟨(v.set "mesh" m).set "q" r',.cons lg (.cons (.set dep (fit_nat (p:=p) (len.trans h.digit)))
    (.cons run (.cons (.set rfl A) (.cons (.set rfl C) .nil)))),
    g.copy ((kp.set (s:="mesh") (by decide) _).set (by decide) _),f.num "depth" (by decide),s,?_,er⟩
  change (m:ℝ) = Design.h X
  rw [em,Design.h,div_pow,one_pow]

end FixedPoint.Online.Proof.Rational
