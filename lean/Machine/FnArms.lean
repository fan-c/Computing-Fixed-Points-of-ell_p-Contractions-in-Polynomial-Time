import Machine.FnPartial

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

open Flip
variable {χ : Interior (scale X) → Bool}

def arm (X : Data (Fin D)) (w : View b₀) (q : View.Key (scale X) → ℝ)
    (χ : Interior (scale X) → Bool) := W (View.T (scale X)) (xi w (scale X) q) χ
def summand (X : Data (Fin D)) (w : View b₀) (q : View.Key (scale X) → ℝ)
    (χ : Interior (scale X) → Bool) (l : Hyp (Fin D)) (i : Interior (scale X)) :=
  Flip.sign (χ i) * unitVec (xi w (scale X) q i) l

def initialW (X : Data (Fin D)) := 3*View.T (scale X)

theorem startShort (B : Band (Tariff.Finite.capacity X)) : Short (B.W 5) (initialW X) := by
  rw [initialW,turns_eq]
  exact shortMul (l:=4) (by simpa using shortLit (n:=3) B (l:=4) (by decide))
    (shortNat _ (Tariff.Finite.fits X).bang)

theorem many : Fintype.card (Interior (scale X)) ≤ (Tariff.Finite.capacity X).H := by
  change Fintype.card (Fin D × Fin ((scale X).N-1)) ≤ _
  rw [Fintype.card_prod,Fintype.card_fin ((scale X).N-1)]
  exact (Tariff.Finite.fits X).bang

theorem signWidth (b : Bool) : Short 0 (Flip.sign b) := by
  unfold Flip.sign;split
  · exact Bits.one
  exact Bits.one.neg

variable (g : Rates X B w₀ q)
include g

theorem Rates.factor (χ : Interior (scale X) → Bool) (l : Hyp (Fin D)) (i : Interior (scale X)) :
    Short (64*B.W 5) (summand X w₀ q χ l i) :=
  ((signWidth (χ i)).mul (g.unit i.1 (View.interior _ i.2).castSucc l)).up (by omega)

theorem Rates.prefix (χ : Interior (scale X) → Bool) (l : Hyp (Fin D)) (k : ℕ) :
    Short (B.W 6) (initialW X+partialSum order2 (summand X w₀ q χ l) k) :=
  seriesSize B many (startShort B) (g.factor χ l) _

theorem Rates.W (χ : Interior (scale X) → Bool) (l : Hyp (Fin D)) :
    Short (B.W 6) (arm X w₀ q χ l) :=
  seriesSize B many (startShort B) (g.factor χ l) Finset.univ

theorem Rates.pool (χ : Interior (scale X) → Bool) :
    Short (B.W 7) (∑ l, arm X w₀ q χ l) :=
  seriesZero (l:=6) B (Tariff.Finite.fits X).hyp (fun l => (g.W χ l).up (by omega))

theorem Rates.projTerm (χ : Interior (scale X) → Bool) (e : Interior (scale X)) (l : Hyp (Fin D)) :
    Short (64*B.W 6) (arm X w₀ q χ l*unitVec (xi w₀ (scale X) q e) l) :=
  ((g.W χ l).mul ((g.unit e.1 (View.interior _ e.2).castSucc l).up
    (B.mono (by decide : 5 ≤ 6)))).up (by omega)

end FixedPoint.Online.Proof.Rational
