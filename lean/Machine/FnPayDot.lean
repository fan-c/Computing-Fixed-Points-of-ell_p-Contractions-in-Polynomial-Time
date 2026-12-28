import Machine.FnPayData

noncomputable section
namespace FixedPoint.Online.Proof.Rational
open Bits Cells Selection RatGame
variable {S : Type} {p : Env S} {a v u : Point S} {m n i j k w : ℕ}
  {b : Tariff.Size} {D : Band b} {x y r₀ : ℝ}

open Design
variable {D : ℕ} [NeZero D] {X : Data (Fin D)} {B : Band (Tariff.Finite.capacity X)}
  {b₀ : FixedPoint.State (Fin D)} {w₀ : View b₀} {d : Fin D} {t : (Design.scale X).Mark}
  {l : Hyp (Fin D)}

open Games
variable {q : View.Key (scale X) → ℝ} {e : (scale X).Edge}

structure DotInput (p : Env S) (X : Data (Fin D)) (w : View b₀) (q : View.Key (scale X) → ℝ)
    (d : Fin D) (e : (scale X).Edge) (v : Point S) : Prop where
  const : Constants p X v
  center : ∀ i : Fin (nc X), (Check.part v.mem.reply (1+i.val):ℝ) = q ((orders X).cols i)
  features : Feature (X:=X) (scale X) w d e d.val v
  tag : cell v "2/tag" d.val e.val = (scale X).markNumber (w.tag (scale X) d e)
  axis : num v "j" = d.val
  edge : num v "e" = e.val

def dotKeep := ["j","e","2/tag","3/feature","1/gap"] ++ keys
theorem DotInput.copy {names : List String} (g : DotInput p X w₀ q d e a)
    (f : Same a v names) (ok : ∀ s ∈ dotKeep, s ∉ names) : DotInput p X w₀ q d e v :=
  ⟨g.const.frame f (fun _ e => ok _ (List.mem_append_right _ e)) (ok _ (by decide)),
    fun i => by rw [f.reply];exact g.center i,
    ⟨fun k => (congrArg Rat.cast (f.heap "3/feature" (ok _ (by decide)) _ _ _)).trans
      (g.features.entry k)⟩,
    (f.cell _ (ok _ (by decide)) _ _).trans g.tag,
    (f.num _ (ok _ (by decide))).trans g.axis,(f.num _ (ok _ (by decide))).trans g.edge⟩

def dotArg := Finite.feature (r "j") (r "e") (r "f")*
  ans (1+Finite.address (r "u") (r "j") (Finite.tag (r "j") (r "e")) (r "f"))
def dotLoop := times "f" (r "S") (inc "dot" dotArg)

set_option maxHeartbeats 1200000 in
theorem DotInput.read (g : DotInput p X w₀ q d e a) (u : num a "u" = hypNum l)
    (k : (scale X).shape.Key) (f : num a "f" = keyPos (scale X).shape k) :
    (val a.mem dotArg:ℝ) =
      w₀.φ (scale X) d e k * q (l,d,w₀.tag (scale X) d e,k) := by
  let t := w₀.tag (scale X) d e
  let i := (orders X).cols.symm (l,d,t,k)
  have ad : ⌊val a.mem (1+Finite.address (r "u") (r "j")
      (Finite.tag (r "j") (r "e")) (r "f"))⌋₊ = 1+i.val := by
    change ⌊(1:ℚ)+(num a "u"*num a "linear"+
      ((num a "j"*num a "marks"+cell a "2/tag" ⌊num a "j"⌋₊ ⌊num a "e"⌋₊)*
        num a "S"+num a "f"))⌋₊ = _
    unfold i
    rw [u,g.const.linear,g.axis,g.edge,Nat.floor_natCast,Nat.floor_natCast,g.tag,
      g.const.marks,g.const.basis,f,addressEq,← positionEq,← add_assoc ((hypNum l:ℚ)*_)]
    rw [← Nat.cast_mul,← Nat.cast_mul,← Nat.cast_add,← Nat.cast_mul,← Nat.cast_add,
      ← Nat.cast_add,← Nat.cast_one (R:=ℚ),← Nat.cast_add,Nat.floor_natCast]
  have obs := g.center i
  unfold i at obs
  rw [Equiv.apply_symm_apply] at obs
  change ((feat a ⌊num a "j"⌋₊ ⌊num a "e"⌋₊ ⌊num a "f"⌋₊ *
    Check.part a.mem.reply ⌊val a.mem (1+Finite.address (r "u") (r "j")
      (Finite.tag (r "j") (r "e")) (r "f"))⌋₊:ℚ):ℝ) = _
  rw [ad,g.axis,g.edge,f,Nat.floor_natCast,Nat.floor_natCast,Nat.floor_natCast,
    Rat.cast_mul,g.features.entry]
  exact congrArg (_*·) obs

theorem DotInput.sum (g : DotInput p X w₀ q d e a) (u : num a "u" = hypNum l)
    (h : Budget p X B) (wide : Rates X B w₀ q) (init : num a "dot" = 0) :
    ∃ v, Runs p dotLoop a v ∧ Same a v ["f","dot"] ∧ (num v "dot":ℝ) = line X w₀ q d e l := by
  have len : dim (scale X).shape ≤ (Tariff.Finite.capacity X).H := by
    rw [dimEq];exact (Tariff.Finite.fits X).basis
  have cnt : ⌊val a.mem (r "S")⌋₊ = dim (scale X).shape := by
    rw [reg,g.const.basis,Nat.floor_natCast,dimEq];rfl
  have go := series (p:=p) B (s:="f") (t:="dot") (l:=3) (e:=dotArg)
    (digitsOf (scale X).shape) (by decide) cnt (len.trans h.fuel) len (h.cap (by decide))
    (show (num a "dot":ℝ) = 0 by rw [init,Rat.cast_zero]) (Bits.zero.up (by omega))
    (wide.product d e l)
    (fun k _ f pos => (g.copy f (by decide)).read ((f.num _ (by decide)).trans u) k
      (by rw [pos,digitsOf_val]))
  obtain ⟨v,z,r,c⟩ := go
  rw [zero_add] at c
  exact ⟨v,z,r,c⟩

end FixedPoint.Online.Proof.Rational
