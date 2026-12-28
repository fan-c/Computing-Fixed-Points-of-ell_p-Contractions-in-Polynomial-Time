import Machine.FnFaceLoops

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

def faceCount (X : Data (Fin D)) := Fintype.card (Hyp (Fin D))*D*marks X

theorem beforeFinish (X : Data (Fin D)) (l : Hyp (Fin D)) (d : Fin D) (t : (scale X).Mark) :
    position X l d t < faceCount X := by
  have e := preceding (hypBound l) d.isLt
  have u := preceding (show hypNum l*D+d.val < Fintype.card (Hyp (Fin D))*D by omega) (markPos t)
  unfold position faceCount;omega

theorem Plan.run (g : Plan p X B w₀ a) :
    ∃ v, Front p Games.beginOuter a v ∧ Filled X w₀ a (faceCount X) v := by
  let z := record a 0 (nc X)
  let u := record z 1 (num a "fee")
  have fit := Tariff.Finite.fits X
  have init : Front p [send 0 (r "nc"),send 1 (r "fee")] a u :=
    .cons (.put rfl rfl rfl g.constants.nc (fit_nat (p:=p) (fit.coarse.trans g.budget.digit)))
      (.cons (.put (show ⌊val z.mem 1⌋₊ = 1 by change ⌊(1:ℚ)⌋₊=1;norm_num) rfl rfl rfl
        (store (g.budget.cap (i:=2) (by decide)) g.width.fee g.constants.fee)) .nil)
  have start : Filled X w₀ a 0 u := by
    have f : Same a z beginKeys := (Same.refl _).write (by decide) _ _ _
    exact ⟨f.write (by decide) _ _ _,by simp [u,z,wire_record],
      by simpa [u,wire_record] using g.constants.fee,by simp⟩
  obtain ⟨v,r,final⟩ := g.hyps start
  exact ⟨v,init.append (.cons r .nil),final⟩

variable (f : Filled X w₀ a (faceCount X) v)
include f

theorem Filled.written (i : Fin (nc X)) :
    (wire v (2+i.val):ℝ) = (w₀.box (scale X)).lo ((orders X).cols i) ∧
    (wire v (2+nc X+i.val):ℝ) = (w₀.box (scale X)).hi ((orders X).cols i) := by
  obtain ⟨⟨l,d,t,k⟩,rfl⟩ := (orders X).cols.symm.surjective i
  rw [Equiv.apply_symm_apply,addressEq]
  have e := f.faces l d t (beforeFinish X l d t)
  have h := key_bound (s:=(scale X).shape) k
  rw [dimEq] at h
  exact ⟨e.left _ h,e.right _ h⟩

theorem Filled.wireOut (const : Constants p X a) :
    Wire v Games.coarseHeader (data v.mem (2+2*nc X)) := by
  have len : (data v.mem (2+2*nc X)).length = 2+2*nc X := by simp [data]
  constructor
  · rw [len]
    change ⌊(2:ℚ)+2*num v "nc"⌋₊ = _
    rw [f.same.num _ (by decide),const.nc]
    have eq : (2:ℚ)+2*(nc X) = ↑(2+2*nc X:ℕ) := by push_cast;rfl
    rw [eq,Nat.floor_natCast]
  · rw [len]

end FixedPoint.Online.Proof.Rational
