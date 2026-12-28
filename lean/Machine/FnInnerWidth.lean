import Machine.FnInnerOpen

noncomputable section
namespace FixedPoint.Online.Proof.Rational
open Bits Cells Selection RatGame
variable {S : Type} {p : Env S} {a v u : Point S} {m n i j k w : ℕ}
  {b : Tariff.Size} {D : Band b} {x y r₀ : ℝ}

open Design
variable {D : ℕ} [NeZero D] {X : Data (Fin D)} {B : Band (Tariff.Finite.capacity X)}
  {b₀ : FixedPoint.State (Fin D)} {w₀ : View b₀} {d : Fin D} {t : (Design.scale X).Mark}
  {l : Hyp (Fin D)}

open Draft Games
variable {C : Span} {u₁ : (shape X).Key → ℝ}

def readVertex (X : Data (Fin D)) (C : Span) (u₁ : (shape X).Key → ℝ) (i : ℕ) :=
  Shape.dot ((shape X).φ₀I C i) u₁

structure SiteSizes (X : Data (Fin D)) (B : Band (Tariff.Finite.capacity X)) (C : Span)
    (u₁ : (shape X).Key → ℝ) : Prop where
  center : ∀ i, Short (B.W 7) (u₁ i)
  vertex : ∀ i k, Short (B.W 8) ((shape X).φ₀I C i k)
  dot : ∀ i, Short (B.W 8) (readVertex X C u₁ i)
  weight : Short (B.W 8) ((shape X).respondI C u₁).val.t
  point : Short (B.W 8) ((shape X).xI C ((shape X).respondI C u₁).val)
  lambda : ∀ i, Short (B.W 8) ((shape X).φI C ((shape X).respondI C u₁).val i)

set_option maxHeartbeats 1600000 in
theorem siteSizes {z : Bank (scale X) (n+1)}
    (h : Budget p X B) (wide : Game.size X ≤ B.W 0) (rd : Game.Ready z)
    (k : Fin D → Fin (scale X).N) (d : Fin D) (u₁ : (shape X).Key → ℝ)
    (input : ∀ i, Short (B.W 7) (u₁ i)) :
    SiteSizes X B (cellAt (scale X) z.view k d) u₁ := by
  let s := scale X
  let C := cellAt s z.view k d
  have u := Game.restart rd (wide.trans (B.mono (by decide : 0 ≤ 1))) (loaded h)
    (Tariff.Finite.fits X)
  let a := (u (Bits.frame (B.W 1)) (fun e => e)).some
  let b := a.mono (U:=Bits.frame (B.W 7))
    (fun t => ⟨t.down.up (B.mono (by decide : 1 ≤ 7))⟩)
  let t : Tariff.Finite.Local (Tariff.Finite.capacity X) (Bits.frame (B.W 7)) s C :=
    ⟨b.fits,b.head,(b.point d (k d).castSucc).up (by decide),(b.point d (k d).succ).up (by decide)⟩
  have given (i) : Bits.frame (B.W 7) (u₁ i) := ⟨input i⟩
  refine ⟨input,fun i l => stepWidth B 7 (by decide) (t.entry i l),?_,?_,?_,?_⟩
  · intro i
    exact stepWidth B 7 (l:=42) (by decide) (Tariff.Can.total b.fits.basis
      (fun j => (t.entry i j).mul (Tariff.Can.read (given j))))
  · exact stepWidth B 7 (by decide) (t.answer u₁ given (fun _ x => x)
      (fun _ _ e => e.up (by decide)))
  · exact stepWidth B 7 (by decide) (t.answer u₁ given _ t.physical)
  · exact fun i => stepWidth B 7 (by decide) (t.answer u₁ given _ (t.feature i))

end FixedPoint.Online.Proof.Rational
