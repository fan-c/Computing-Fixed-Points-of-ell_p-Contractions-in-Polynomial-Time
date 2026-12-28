import Machine.FnGapRun

noncomputable section
namespace FixedPoint.Online.Proof.Rational
open Bits Cells Selection RatGame
variable {S : Type} {p : Env S} {a v u : Point S} {m n i j k w : ℕ}
  {b : Tariff.Size} {D : Band b} {x y r₀ : ℝ}

open Design
variable {J : Type} [Fintype J] [Nonempty J] {X : Data J} {B : Band (Tariff.Finite.capacity X)}
local instance (s : String) : Decidable (Init.legalName s) := by unfold Init.legalName;infer_instance
local instance (d s : String) : Decidable (Init.other d s) := by unfold Init.other;infer_instance

def layersKeys := horizonKeys ++ ["layers"]

theorem Layers.copy (g : Layers p X a) (h : Keeps a v layersKeys)
    (gap : ∀ i, cell v "1/gap" i 0 = cell a "1/gap" i 0) : Layers p X v :=
  ⟨g.toHorizon.copy (h.fewer (by decide)),(h _ (by decide)).trans g.layers,
    fun i hi => (congrArg Rat.cast (gap i)).trans (g.offsets i hi)⟩

def countCmd := [set "marks" ((r "R")+1+2*(r "layers")),
  set "nf" ((r "d")*(r "S")),set "linear" ((r "nf")*(r "marks")),set "nc" ((r "hyps")*(r "linear"))]

def marks (X : Data J) := Fintype.card (Design.scale X).Mark
def nf (X : Data J) := Inner.dim (Design.scale X).shape
def linear (X : Data J) := Fintype.card (View.Coord (Design.scale X))
def nc (X : Data J) := View.dim (Design.scale X)

theorem marksEq (X : Data J) : marks X = Design.R X+1+2*layers X := by
  have e : ⌈1/(Design.scale X).ρ⌉₊ = Design.R X := by
    change ⌈1/(1/(Design.R X:ℝ))⌉₊ = _
    rw [one_div,one_div,inv_inv,Nat.ceil_natCast]
  simp only [marks,Scale.Mark,Fintype.card_sum,Fintype.card_option,Fintype.card_prod,
    Fintype.card_bool,Fintype.card_fin,e,layers]
  omega

theorem nfEq (X : Data J) : nf X = Fintype.card J * Design.S X := by
  rw [nf,Inner.dim,Fintype.card_prod];rfl

theorem linearEq (X : Data J) : linear X = nf X * marks X := by
  rw [linear,Fintype.card_prod,Fintype.card_prod,nfEq]
  change Fintype.card J * (marks X * Design.S X) = _
  ring

theorem ncEq (X : Data J) : nc X = Fintype.card (Hyp J) * linear X := by
  rw [nc,View.dim,Fintype.card_prod];rfl

structure Constants (p : Env S) (X : Data J) (v : Point S) extends Layers p X v where
  marks : num v "marks" = Rational.marks X
  nf : num v "nf" = Rational.nf X
  linear : num v "linear" = Rational.linear X
  nc : num v "nc" = Rational.nc X

set_option maxHeartbeats 1200000 in
theorem countsRun (h : Budget p X B) (g : Layers p X a) :
    ∃ v, Front p countCmd a v ∧ Constants p X v := by
  have fit := Tariff.Finite.fits X
  let u := a.set "marks" (marks X)
  let v := u.set "nf" (nf X)
  let y := v.set "linear" (linear X)
  let z := y.set "nc" (nc X)
  have w : linear X ≤ p.W := by
    have c : nc X ≤ p.W := fit.coarse.trans h.digit
    rw [ncEq] at c
    exact le_trans (Nat.le_mul_of_pos_left _ Fintype.card_pos) c
  have em : val a.mem (r "R"+1+2*r "layers") = marks X := by
    change num a "R"+1+2*num a "layers" = _
    rw [g.scale,g.layers,marksEq];push_cast;rfl
  have en : val u.mem (r "d"*r "S") = nf X := by
    change num a "d"*num a "S" = _
    rw [g.d,g.basis,nfEq,Nat.cast_mul]
  have el : val v.mem (r "nf"*r "marks") = linear X := by
    change (nf X:ℚ)*marks X = _
    rw [linearEq,Nat.cast_mul]
  have ec : val y.mem (r "hyps"*r "linear") = nc X := by
    change num a "hyps"*linear X = _
    rw [g.hyps,ncEq,Nat.cast_mul]
  have keep : Keeps a z layersKeys :=
    (((Keeps.refl.set (s:="marks") (by decide) _).set (s:="nf") (by decide) _).set
      (s:="linear") (by decide) _).set (by decide) _
  exact ⟨z,.cons (.set em (fit_nat (p:=p) (fit.marks.trans h.digit)))
    (.cons (.set en (fit_nat (p:=p) (fit.fine.trans h.digit)))
    (.cons (.set el (fit_nat (p:=p) w))
    (.cons (.set ec (fit_nat (p:=p) (fit.coarse.trans h.digit))) .nil))),
    g.copy keep (fun i => by simp [z,y,v,u,afterSet]),rfl,rfl,rfl,rfl⟩

end FixedPoint.Online.Proof.Rational
