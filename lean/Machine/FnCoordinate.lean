import Machine.FnEdgeSize

noncomputable section
namespace FixedPoint.Online.Proof.Rational
open Bits Cells Selection RatGame
variable {S : Type} {p : Env S} {a v u : Point S} {m n i j k w : ℕ}
  {b : Tariff.Size} {D : Band b} {x y r₀ : ℝ}

open Design
variable {D : ℕ} [NeZero D] {X : Data (Fin D)} {B : Band (Tariff.Finite.capacity X)}
  {b₀ : FixedPoint.State (Fin D)} {w₀ : View b₀} {d : Fin D} {t : (Design.scale X).Mark}
  {l : Hyp (Fin D)}

open Dialog Check

variable {key : Fin D → Fin (scale X).N} {wit : w₀.Witness (scale X) key}

def coordinates (X : Data (Fin D)) : View.Coord (scale X) ≃ Fin (linear X) :=
  castOrders (blocks (Equiv.refl (Fin D)) (blocks (scale X).markOrder (digitsOf (scale X).shape)))

def coord (X : Data (Fin D)) (i : View.Coord (scale X)) :=
  loc X i.1 i.2.1 i.2.2

theorem coordsAt (X : Data (Fin D)) (i : View.Coord (scale X)) :
    (coordinates X i).val = coord X i := by
  obtain ⟨j,t,f⟩ := i
  unfold coordinates
  erw [castOrders_val,blocks_val,blocks_val,digitsOf_val,dimEq]
  change j.val*(marks X*Design.S X) + ((scale X).markNumber t*Design.S X+_) =
    (j.val*marks X+(scale X).markNumber t)*Design.S X+_
  ring

theorem coordUnique (X : Data (Fin D)) {i j : View.Coord (scale X)} (e : coord X i = coord X j) :
    i=j := (coordinates X).injective (Fin.ext (by rw [coordsAt,coordsAt,e]))

theorem coordLt (X : Data (Fin D)) (i : View.Coord (scale X)) :
    coord X i < linear X := (coordsAt X i) ▸ (coordinates X i).isLt

theorem linearRoom (X : Data (Fin D)) : linear X ≤ (Tariff.Finite.capacity X).H := by
  have le : nc X ≤ (Tariff.Finite.capacity X).H := (Tariff.Finite.fits X).coarse
  rw [ncEq] at le
  exact (Nat.le_mul_of_pos_left _ Fintype.card_pos).trans le

theorem place (X : Data (Fin D)) (l : Hyp (Fin D)) (i : View.Coord (scale X)) :
    ((orders X).cols.symm (l,i)).val = hypNum l*linear X+coord X i := by
  obtain ⟨j,t,f⟩ := i
  rw [addressEq,← positionEq,add_assoc];rfl

theorem flattenAt {d c f : E} {j : Fin D} {m : (scale X).Mark} {i : (scale X).shape.Key}
    (g : Constants p X a)
    (dj : val a.mem d = j.val) (cm : val a.mem c = (scale X).markNumber m)
    (fi : val a.mem f = keyPos (scale X).shape i) :
    val a.mem (Finite.flatten d c f) = loc X j m i := by
  change (val a.mem d * num a "marks" + val a.mem c)*num a "S"+val a.mem f = _
  rw [dj,cm,fi,g.marks,g.basis,loc];push_cast;rfl

end FixedPoint.Online.Proof.Rational
