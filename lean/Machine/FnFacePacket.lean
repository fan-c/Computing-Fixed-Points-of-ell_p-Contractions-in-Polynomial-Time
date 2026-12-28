import Machine.FnFaceStore

noncomputable section
namespace FixedPoint.Online.Proof.Rational
open Bits Cells Selection RatGame
variable {S : Type} {p : Env S} {a v u : Point S} {m n i j k w : ℕ}
  {b : Tariff.Size} {D : Band b} {x y r₀ : ℝ}

open Design
variable {D : ℕ} [NeZero D] {X : Data (Fin D)} {B : Band (Tariff.Finite.capacity X)}
  {b₀ : FixedPoint.State (Fin D)} {w₀ : View b₀} {d : Fin D} {t : (Design.scale X).Mark}
  {l : Hyp (Fin D)}

def sends := times "f" (r "S") sendFace
set_option maxHeartbeats 1600000 in
theorem sendFaces (h : Budget p X B) (const : Constants p X a)
    (f : AtFace X w₀ l d t a) (width : Narrow X B w₀) (slots : Slots X w₀ l d t a v) :
    ∃ y, Runs p sends v y ∧ Emission v (position X l d t * Design.S X) (nc X) (Design.S X) y := by
  have fit := Tariff.Finite.fits X
  have C := const.frame slots.same (by decide) (by decide)
  have cnt : ⌊val v.mem (r "S")⌋₊ = Design.S X := by rw [reg,C.basis,Nat.floor_natCast]
  let j := position X l d t * Design.S X
  have empty : Emission v j (nc X) 0 v := ⟨.refl _,fun _ _ _ => rfl,by simp,by simp⟩
  apply iterate (R:=Emission v j (nc X)) cnt (fit.basis.trans h.fuel) empty
  intro i lt u e
  have ax : num u "u" = hypNum l :=
    (e.same.num _ (by decide)).trans ((slots.same.num _ (by decide)).trans f.hyp)
  have co : num u "j" = d.val :=
    (e.same.num _ (by decide)).trans ((slots.same.num _ (by decide)).trans f.axis)
  have mk : num u "c" = (scale X).markNumber t :=
    (e.same.num _ (by decide)).trans ((slots.same.num _ (by decide)).trans f.pos)
  have A := C.frame e.same (by decide) (by decide)
  apply emitStep e (addressBound X l d t i lt) (fit.coarse.trans h.digit) _ C.nc
    (store (h.cap (i:=2) (by decide)) (width.lo l d t) slots.lower)
    (store (h.cap (i:=2) (by decide)) (width.hi l d t) slots.higher)
  change num u "u"*num u "linear"+((num u "j"*num u "marks"+num u "c")*num u "S"+i) = _
  unfold j
  rw [ax,co,mk,A.linear,A.marks,A.basis,← positionEq]
  push_cast
  exact (add_assoc _ _ _).symm

def beginKeys := ["u","j","c"] ++ faceKeys ++ sendKeys
def faceBlock := block (faceCmd ++ storeCmd ++ [sends])

structure Sent (X : Data (Fin D)) (w : View b₀) (v : Point S) (l : Hyp (Fin D))
    (d : Fin D) (t : (scale X).Mark) : Prop where
  lo : (slot (X:=X) v "3/low" l d t:ℝ) = loFace (X:=X) (scale X) w l d t
  hi : (slot (X:=X) v "3/high" l d t:ℝ) = hiFace (X:=X) (scale X) w l d t
  left : ∀ k, k < Design.S X →
    (wire v (2+(position X l d t*Design.S X+k)):ℝ) = loFace (X:=X) (scale X) w l d t
  right : ∀ k, k < Design.S X →
    (wire v (2+nc X+(position X l d t*Design.S X+k)):ℝ) = hiFace (X:=X) (scale X) w l d t

structure Filled (X : Data (Fin D)) (w : View b₀) (a : Point S) (k : ℕ) (v : Point S) : Prop where
  same : Same a v beginKeys
  dim : wire v 0 = nc X
  fee : (wire v 1:ℝ) = X.fee
  faces : ∀ l d t, position X l d t < k → Sent X w v l d t

theorem Filled.set {s : String} (g : Filled X w₀ a k v)
    (ok : s ∈ ["u","j","c"]) (q : ℚ) : Filled X w₀ a k (v.set s q) := by
  have f := g.same.set (List.mem_append_left _ (List.mem_append_left _ ok)) q
  rcases List.mem_cons.mp ok with rfl | h
  · exact ⟨f,g.dim,g.fee,fun l d t e => ⟨(g.faces l d t e).lo,(g.faces l d t e).hi,
      (g.faces l d t e).left,(g.faces l d t e).right⟩⟩
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl <;> exact ⟨f,g.dim,g.fee,fun l d t e =>
    ⟨(g.faces l d t e).lo,(g.faces l d t e).hi,(g.faces l d t e).left,(g.faces l d t e).right⟩⟩

end FixedPoint.Online.Proof.Rational
