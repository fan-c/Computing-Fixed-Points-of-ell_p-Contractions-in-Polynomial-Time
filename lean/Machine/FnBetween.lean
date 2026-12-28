import Machine.FnKnotOrder

noncomputable section
namespace FixedPoint.Online.Proof.Rational
open Bits Cells Selection RatGame
variable {S : Type} {p : Env S} {a v u : Point S} {m n i j k w : ℕ}
  {b : Tariff.Size} {D : Band b} {x y r₀ : ℝ}


open Slices
variable {c : Curve m} {names : List String}

open Finset
variable {U V : Profile} {J : Type} [Fintype J] {X : Data J}

open Design
variable [Nonempty J] {B : Band (Tariff.Finite.capacity X)} {R : ℝ → Prop}

def Between (U V : Profile) (w j : ℕ) (R : ℝ → Prop) (v : Point S) :=
  ∃ m, ∃ c : Curve m, Slices.Reads v j c ∧ Refines U V c w ∧ ∀ x, R x → c.knot x

theorem startBetween (g : Measured X U w) (ax : Axis a j U)
    (h : U.keys ⊆ V.keys) : Between U V w j (fun _ => False) a := by
  exact ⟨_,g.curve,g.reads ax,⟨g.widths,fun _ e => h (keyEdge U e),
    fun _ e => keyAt e,fun _ e _ lo top => U.constant_on e lo top⟩,by simp⟩

theorem Between.add {value : E} (b : Between U V (B.W 0) j R a) (h : Budget p X B)
    (g : Measured X V (B.W 0)) (axis : num a "j" = j) (idx : j ≤ p.W)
    (cut : (val (a.set "ja" j).mem value:ℝ) = x) (mark : x ∈ V.keys) :
    ∃ v, Runs p (insertKnot (r "j") value) a v ∧ Wall a v j insertKeys ∧
      Between U V (B.W 0) j (fun y => R y ∨ y = x) v := by
  obtain ⟨m,c,data,f,done⟩ := b
  have lim : m ≤ (Tariff.Finite.capacity X).H := f.bound.trans g.len
  have size : m+1 ≤ p.W := by
    have t := (enlarge B 0).trans (h.cap (by decide))
    have e := lim.trans (B.base 0)
    omega
  obtain ⟨hx,small⟩ := keyShort g mark
  obtain ⟨v,n,d,run,fr,reads,_,valid,new,old⟩ := insertMark (axis:=r "j") data f
    (lim.trans h.fuel) size (h.cap (by decide)) axis idx cut hx mark small
  refine ⟨v,run,fr,n,d,reads,valid,?_⟩
  intro y hy
  rcases hy with q|rfl
  · exact old _ (done _ q)
  exact new

theorem Between.copy (b : Between U V w j R a) (f : Same a v names)
    (ok : ∀ s ∈ Slices.axisNames, s ∉ names) (T : ℝ → Prop) (sub : ∀ x, T x → R x) :
    Between U V w j T v := by
  obtain ⟨m,c,r,d,all⟩ := b
  exact ⟨m,c,r.frame f ok,d,fun x e => all _ (sub x e)⟩

end FixedPoint.Online.Proof.Rational
