import Machine.FnFaceIndex

noncomputable section
namespace FixedPoint.Online.Proof.Rational
open Bits Cells Selection RatGame
variable {S : Type} {p : Env S} {a v u : Point S} {m n i j k w : ℕ}
  {b : Tariff.Size} {D : Band b} {x y r₀ : ℝ}

open Design
variable {D : ℕ} [NeZero D] {X : Data (Fin D)} {B : Band (Tariff.Finite.capacity X)}
  {b₀ : FixedPoint.State (Fin D)} {w₀ : View b₀} {d : Fin D} {t : (Design.scale X).Mark}
  {l : Hyp (Fin D)}

def sendKeys := ["f","offset","1/wire"]
def sendFace := block [set "offset" (Finite.address (r "u") (r "j") (r "c") (r "f")),
  send (2+(r "offset")) (r "lower"),send (2+(r "nc")+(r "offset")) (r "higher")]
structure Emission (a : Point S) (j n i : ℕ) (v : Point S) : Prop where
  same : Same a v sendKeys
  old : ∀ k, (k < 2+j ∨ 2+j+i ≤ k) → (k < 2+n+j ∨ 2+n+j+i ≤ k) → wire v k = wire a k
  low : ∀ k, k < i → wire v (2+(j+k)) = num a "lower"
  high : ∀ k, k < i → wire v (2+n+(j+k)) = num a "higher"

theorem emitStep (e : Emission a j n i v) (bound : j+i < n) (size : n ≤ p.W)
    (atOfs : val (v.set "f" i).mem (Finite.address (r "u") (r "j") (r "c") (r "f")) =
      ((j+i:ℕ):ℚ)) (width : num a "nc" = n)
    (lo : bitsOK p.W (num a "lower")) (hi : bitsOK p.W (num a "higher")) :
    ∃ u, Runs p sendFace (v.set "f" i) u ∧ Emission a j n (i+1) u := by
  let z := (v.set "f" i).set "offset" (j+i:ℕ)
  let y := record z (2+(j+i)) (num a "lower")
  let u := record y (2+n+(j+i)) (num a "higher")
  have f : Same a z sendKeys := (e.same.set (by decide) _).set (by decide) _
  have g : Same a y sendKeys := f.write (by decide) _ _ _
  have l : ⌊val z.mem (2+r "offset")⌋₊ = 2+(j+i) := by
    change ⌊(2:ℚ)+↑(j+i:ℕ)⌋₊ = _
    rw [← Nat.cast_ofNat (R:=ℚ) (n:=2),← Nat.cast_add,Nat.floor_natCast]
  have r' : ⌊val y.mem (2+r "nc"+r "offset")⌋₊ = 2+n+(j+i) := by
    change ⌊(2:ℚ)+num y "nc"+↑(j+i:ℕ)⌋₊ = _
    rw [g.num _ (by decide),width,← Nat.cast_ofNat (R:=ℚ) (n:=2),
      ← Nat.cast_add,← Nat.cast_add,Nat.floor_natCast]
  have run : Front p [set "offset" (Finite.address (r "u") (r "j") (r "c") (r "f")),
      send (2+r "offset") (r "lower"),send (2+r "nc"+r "offset") (r "higher")] (v.set "f" i) u :=
    .cons (.set atOfs (fit_nat (p:=p) (bound.le.trans size)))
      (.cons (.put l rfl rfl (f.num "lower" (by decide)) lo)
        (.cons (.put r' rfl rfl (g.num "higher" (by decide)) hi) .nil))
  have keep (k) : wire u k =
      if k=2+n+(j+i) then num a "higher" else if k=2+(j+i) then num a "lower" else wire v k := by
    unfold u y;rw [wire_record,wire_record];rfl
  refine ⟨u,run.blockRun,g.write (by decide) _ _ _,?_,?_,?_⟩
  · intro k l h
    rw [keep,if_neg (by omega),if_neg (by omega)]
    exact e.old k (by omega) (by omega)
  · intro k lt;rw [keep,if_neg (by omega)]
    split
    · rfl
    · exact e.low _ (by omega)
  intro k lt;rw [keep]
  split
  · rfl
  · rw [if_neg (by omega)];exact e.high _ (by omega)

end FixedPoint.Online.Proof.Rational
