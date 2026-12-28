import Machine.FnFaceRun

noncomputable section
namespace FixedPoint.Online.Proof.Rational
open Bits Cells Selection RatGame
variable {S : Type} {p : Env S} {a v u : Point S} {m n i j k w : ℕ}
  {b : Tariff.Size} {D : Band b} {x y r₀ : ℝ}

open Design
variable {D : ℕ} [NeZero D] {X : Data (Fin D)} {B : Band (Tariff.Finite.capacity X)}
  {b₀ : FixedPoint.State (Fin D)} {w₀ : View b₀} {d : Fin D} {t : (Design.scale X).Mark}
  {l : Hyp (Fin D)}

def position (X : Data (Fin D)) (l : Hyp (Fin D)) (d : Fin D) (t : (Design.scale X).Mark) :=
  (hypNum l*D+d.val)*marks X+(Design.scale X).markNumber t

theorem positionEq (X : Data (Fin D)) (l : Hyp (Fin D)) (d : Fin D)
    (t : (Design.scale X).Mark) (i : ℕ) :
    hypNum l*linear X+(d.val*marks X+(scale X).markNumber t)*Design.S X+i =
      position X l d t * Design.S X + i := by
  rw [linearEq,nfEq,Fintype.card_fin,position];ring

theorem addressEq (X : Data (Fin D)) (l : Hyp (Fin D)) (d : Fin D) (t : (Design.scale X).Mark)
    (k : (Design.scale X).shape.Key) :
    ((orders X).cols.symm (l,d,t,k)).val = position X l d t*Design.S X +
      keyPos (Design.scale X).shape k := by
  rw [outer_index]
  rw [dimEq,position,marks]
  change hypNum l*(D*Design.S X*Fintype.card (scale X).Mark)+
    (d.val*Fintype.card (scale X).Mark+(scale X).markNumber t)*Design.S X+_ = _
  ring

theorem addressBound (X : Data (Fin D)) (l : Hyp (Fin D)) (d : Fin D)
    (t : (Design.scale X).Mark) (i : ℕ) (hi : i < Design.S X) :
    position X l d t * Design.S X + i < nc X := by
  have all : ∀ i < dim (scale X).shape, position X l d t * Design.S X + i < nc X := by
    refine visitKey (scale X).shape (P:=fun i => position X l d t * Design.S X + i < nc X) ?_
    intro k;rw [← addressEq];exact ((orders X).cols.symm (l,d,t,k)).isLt
  exact all i (by rw [dimEq];exact hi)

theorem pairUnique (le : i < n) (lt : j < n) (eq : m*n+i = k*n+j) :
    m = k ∧ i = j := by
  have a : m < k → False := by
    intro h
    have z := Nat.mul_le_mul_right n (show m+1 ≤ k from h)
    rw [Nat.succ_mul] at z;omega
  have c : k < m → False := by
    intro h
    have z := Nat.mul_le_mul_right n (show k+1 ≤ m from h)
    rw [Nat.succ_mul] at z;omega
  have h : m=k := Nat.le_antisymm (Nat.le_of_not_gt c) (Nat.le_of_not_gt a)
  subst k;exact ⟨rfl,by omega⟩

theorem positionInject {l' : Hyp (Fin D)} {d' : Fin D} {t' : (scale X).Mark}
    (eq : position X l d t = position X l' d' t') :
    l=l' ∧ d=d' ∧ t=t' := by
  obtain ⟨ed,et⟩ := pairUnique (markPos t) (markPos t') eq
  obtain ⟨el,ej⟩ := pairUnique d.isLt d'.isLt ed
  exact ⟨hypInject el,Fin.ext ej,markInject X et⟩

structure Narrow (X : Data (Fin D)) (B : Band (Tariff.Finite.capacity X)) (w : View b₀) : Prop where
  fee : Short (B.W 2) X.fee
  lo : ∀ l d t, Short (B.W 2) (loFace (X:=X) (scale X) w l d t)
  hi : ∀ l d t, Short (B.W 2) (hiFace (X:=X) (scale X) w l d t)

theorem narrow {z : Bank (Design.scale X) (n+1)}
    (h : Budget p X B) (wide : Game.size X ≤ B.W 0) (rd : Game.Ready z) : Narrow X B z.view := by
  obtain ⟨fee,bnd⟩ := openingSize h wide rd
  let k := Classical.ofNonempty (α:=(scale X).shape.Key)
  exact ⟨fee,fun l d t => (bnd (l,d,t,k)).1,fun l d t => (bnd (l,d,t,k)).2⟩

end FixedPoint.Online.Proof.Rational
