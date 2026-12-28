import Machine.FnMesh

noncomputable section
namespace FixedPoint.Online.Proof.Rational
open Bits Cells Selection RatGame
variable {S : Type} {p : Env S} {a v u : Point S} {m n i j k w : ℕ}
  {b : Tariff.Size} {D : Band b} {x y r₀ : ℝ}

open Design
variable {J : Type} [Fintype J] [Nonempty J] {X : Data J} {B : Band (Tariff.Finite.capacity X)}
local instance (s : String) : Decidable (Init.legalName s) := by unfold Init.legalName;infer_instance
local instance (d s : String) : Decidable (Init.other d s) := by unfold Init.other;infer_instance

def meshKeys := parametersKeys ++ ["depth","sites","mesh","q"]

omit [Nonempty J] in
theorem Mesh.copy (g : Mesh p X a) (h : Keeps a v meshKeys) : Mesh p X v :=
  ⟨g.toParameters.copy (h.fewer (by decide)),
    (h "depth" (by decide)).trans g.depth,
    (congrArg Rat.cast (h "sites" (by decide))).trans g.sites,
    (congrArg Rat.cast (h "mesh" (by decide))).trans g.mesh,
    (congrArg Rat.cast (h "q" (by decide))).trans g.ratio⟩

def bandsCmd := [logInto "bands" (r "q") (r "sites"),dl "degree" (4/(r "zeta")),
  set "S" (2*((r "bands")+1)*((r "degree")+1)),
  set "L" (96*(r "d")*(r "d")*(r "d")*(r "S")*(1+(r "M")))]

structure Bands (p : Env S) (X : Data J) (v : Point S) extends Mesh p X v where
  bands : num v "bands" = (shape X).k
  degree : num v "degree" = (shape X).n
  basis : num v "S" = Design.S X
  length : num v "L" = L X

theorem basisEq (X : Data J) :
    Design.S X = 2*((shape X).k+1)*((shape X).n+1) := by
  simp [Design.S,Draft.Shape.Key,Draft.Shape.Tag]

theorem lengthEq (X : Data J) :
    L X = 96*(Fintype.card J)^3*Design.S X*(1+X.Mbits) := by
  let n := 96*(Fintype.card J)^3*Design.S X*(1+X.Mbits)
  have e : 96*(Fintype.card J:ℝ)^3*Design.S X*Design.width X = (n:ℝ) := by
    unfold Design.width n;push_cast;rfl
  rw [L,e,Nat.ceil_natCast]

theorem lengthLimit (X : Data J) : L X ≤ (Tariff.Finite.capacity X).H :=
  Tariff.Finite.below ((L_size X).up X.lift_base) (by decide)

set_option maxHeartbeats 1100000 in
theorem bandsRun (h : Budget p X B) (g : Mesh p X a) :
    ∃ v, Front p bandsCmd a v ∧ Bands p X v := by
  have fit := Tariff.Finite.fits X
  have eqn : ⌈Real.logb (q X) (2^Design.bits X)⌉₊ = (shape X).k := by
    change _ = Design.k X
    rw [Design.k,Design.h,div_pow,one_pow,one_div,one_div,inv_inv];rfl
  obtain ⟨u,lg,_,bands,k⟩ := logRun (p:=p) (a:=a) (base:=r "q") (d:="bands")
    (goal:=r "sites") (by decide) g.ratio g.sites g.lim (Design.step X).2.2 (by positivity) h.ratio
    ((meshBound X B).up (B.mono (by decide))) eqn (Nat.le_of_succ_le fit.tags)
    (h.cap (by decide)) h.fuel
  have keep : Keeps a u meshKeys := Keeps.refl.afterLog k (by decide)
  have c := g.copy keep
  have e : (val (u.set "logBase" 2).mem (4/r "zeta"):ℝ) = 4/X.z := by
    change ((4/num u "zeta":ℚ):ℝ) = _
    rw [Rat.cast_div,Rat.cast_ofNat,c.zeta]
  have degreeEq : ⌈Real.logb 2 (4/X.z)⌉₊ = (shape X).n := by
    change _ = ⌈Real.logb 2 (1/(X.z/4))⌉₊
    rw [div_div_eq_mul_div,one_mul]
  obtain ⟨v,lg2,_,deg,f⟩ := logRun (p:=p) (a:=u) (base:=2) (d:="degree")
    (goal:=4/r "zeta") (by decide) (show ((2:ℚ):ℝ)=2 by norm_num) e c.lim (by norm_num)
    (div_pos (by norm_num) X.z_pos) (litTwo B) (shortDiv (litFour B) h.zeta)
    degreeEq (Nat.le_of_succ_le fit.degree) (h.cap (by decide)) h.fuel
  have kp := keep.afterLog f (by decide)
  have y := g.copy kp
  have b' := (f "bands" (by decide)).trans bands
  have ss : val v.mem (2*(r "bands"+1)*(r "degree"+1)) = Design.S X := by
    change 2*(num v "bands"+1)*(num v "degree"+1) = _
    rw [b',deg,basisEq];push_cast;rfl
  let z := v.set "S" (Design.S X)
  have l : val z.mem (96*r "d"*r "d"*r "d"*r "S"*(1+r "M")) = L X := by
    change 96*num v "d"*num v "d"*num v "d"*(Design.S X:ℚ)*(1+num v "M") = _
    rw [y.d,y.count,lengthEq];push_cast;ring
  refine ⟨z.set "L" (L X),.cons lg (.cons lg2 (.cons (.set ss (fit_nat (p:=p)
    (fit.basis.trans h.digit))) (.cons (.set l (fit_nat (p:=p) ((lengthLimit X).trans h.digit)))
    .nil))),g.copy ((kp.set (s:="S") (by decide) _).set (by decide) _),b',deg,rfl,rfl⟩

end FixedPoint.Online.Proof.Rational
