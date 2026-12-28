import Machine.FnSeries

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

def line (X : Data (Fin D)) (w : View b₀) (q : View.Key (scale X) → ℝ) (d : Fin D)
    (e : (scale X).Edge) (l : Hyp (Fin D)) := w.table (scale X) q l d e

structure Rates (X : Data (Fin D)) (B : Band (Tariff.Finite.capacity X)) (w : View b₀)
    (q : View.Key (scale X) → ℝ) : Prop where
  input : ∀ k, Short (B.W 3) (q k)
  basis : ∀ d e k, Short (B.W 2) (w.φ (scale X) d e k)

theorem rates {z : Bank (scale X) (n+1)}
    (h : Budget p X B) (wide : Game.size X ≤ B.W 0) (rd : Game.Ready z)
    (input : ∀ k, Short (B.W 3) (q k)) : Rates X B z.view q := by
  have u := Game.restart rd (wide.trans (B.mono (by decide : 0 ≤ 1))) (loaded h)
    (Tariff.Finite.fits X)
  let a := (u (Bits.frame (B.W 1)) (fun e => e)).some
  exact ⟨input,fun d e k => stepWidth B 1 (by decide) (a.feature d e k)⟩

variable (g : Rates X B w₀ q)
include g

theorem Rates.product (d : Fin D) (e : (scale X).Edge) (l : Hyp (Fin D)) (k : (scale X).shape.Key) :
    Short (64*B.W 3) (w₀.φ (scale X) d e k*q (l,d,w₀.tag (scale X) d e,k)) := by
  have y := (g.basis d e k).up (B.mono (by decide : 2 ≤ 3))
  exact (y.mul (g.input _)).up (by omega)

theorem Rates.total (d : Fin D) (e : (scale X).Edge) (l : Hyp (Fin D)) :
    Short (B.W 4) (line X w₀ q d e l) :=
  seriesZero (l:=3) B (Tariff.Finite.fits X).basis (g.product d e l)

omit g in
theorem absWidth (h : Short n x) : Short n |x| := by
  rcases le_total 0 x with e|e
  · rwa [abs_of_nonneg e]
  rw [abs_of_nonpos e];exact h.neg

theorem Rates.maximum (d : Fin D) (e : (scale X).Edge) :
    Short (B.W 4) (Flip.norm (line X w₀ q d e)) := by
  obtain ⟨i,_,eq⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun h => |line X w₀ q d e h|)
  rw [Flip.norm,eq];exact absWidth (g.total d e i)

theorem Rates.unit (d : Fin D) (e : (scale X).Edge) (l : Hyp (Fin D)) :
    Short (B.W 5) (Flip.unitVec (line X w₀ q d e) l) :=
  shortDiv (g.total d e l) (g.maximum d e)

omit g in
def hypOrder (D : ℕ) : Hyp (Fin D) ≃ Fin (Fintype.card (Hyp (Fin D))) :=
  castOrders (blocks (Equiv.refl (Fin D)) face)

omit g [NeZero D] in
theorem hypVal (l : Hyp (Fin D)) : (hypOrder D l).val = hypNum l := by
  rcases l with ⟨i,_|_⟩ <;> simp [hypOrder,castOrders_val,blocks_val,hypNum,face,mul_comm]

end FixedPoint.Online.Proof.Rational
