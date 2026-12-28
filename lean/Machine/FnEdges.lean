import Machine.FnSideOrder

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

open Finset

def endpoint (k : Fin D → Fin (scale X).N) (j : Hyp (Fin D)) := adjEdge (k j.1) j.2

variable (w : w₀.Witness (scale X) key)

def offsetPart (j : Hyp (Fin D)) :=
  |w.c j.1 (endpoint (X:=X) key j)| * w₀.mean (scale X) j.1 (endpoint (X:=X) key j)

def costPart (q : View.Key (scale X) → ℝ) (l j : Hyp (Fin D)) :=
  w.c j.1 (endpoint (X:=X) key j) * w₀.table (scale X) q l j.1 (endpoint (X:=X) key j)

def slopePart (i : View.Coord (scale X)) (j : Hyp (Fin D)) :=
  let e := endpoint (X:=X) key j
  if j.1=i.1 ∧ w₀.tag (scale X) j.1 e=i.2.1 then
    w.c j.1 e * w₀.φ (scale X) j.1 e i.2.2 else 0

def tally (f : Hyp (Fin D) → ℝ) (i : ℕ) := partialSum hypNum f i
omit [NeZero D] in
theorem tallyFirst (f : Hyp (Fin D) → ℝ) : tally f 0 = 0 := partialFirst _ _
omit [NeZero D] in
theorem tallyNext (f : Hyp (Fin D) → ℝ) (j : Hyp (Fin D)) :
    tally f (hypNum j+1) = tally f (hypNum j)+f j :=
  partialNext (ord:=hypNum) (fun _ _ e => hypInject e) f j
omit [NeZero D] in
theorem tallyLast (f : Hyp (Fin D) → ℝ) :
    tally f (Fintype.card (Hyp (Fin D))) = ∑ j, f j := partialLast hypBound _

theorem offsetEq :
    tally (offsetPart w) (Fintype.card (Hyp (Fin D))) = FixedPoint.D w.c (w₀.mean (scale X)) := by
  rw [tallyLast]
  exact bothSides w (fun j e => |w.c j e| *w₀.mean (scale X) j e) (fun _ _ eq => by simp [eq])

theorem costEq (q : View.Key (scale X) → ℝ) (l : Hyp (Fin D)) :
    tally (costPart w q l) (Fintype.card (Hyp (Fin D))) = pairing w.c (w₀.table (scale X) q l) := by
  rw [tallyLast]
  exact bothSides w (fun j e => w.c j e*w₀.table (scale X) q l j e) (fun _ _ eq => by simp [eq])

theorem slopeEq (i : View.Coord (scale X)) :
    tally (slopePart w i) (Fintype.card (Hyp (Fin D))) =
      w₀.slope (scale X) w.c i.1 i.2.1 i.2.2 := by
  let f := fun (d : Fin D) (e : (scale X).Edge) =>
    if d=i.1 ∧ w₀.tag (scale X) d e=i.2.1 then
      w.c d e * w₀.φ (scale X) d e i.2.2 else 0
  rw [tallyLast]
  refine (bothSides w f (fun _ _ e => by simp [f,e])).trans ?_
  rw [sum_eq_single i.1]
  · simp [f,View.slope]
  · intro j _ ne;simp [f,ne]
  simp

end FixedPoint.Online.Proof.Rational
