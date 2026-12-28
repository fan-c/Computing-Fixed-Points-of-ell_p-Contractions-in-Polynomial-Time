import Machine.FnFacePacket

noncomputable section
namespace FixedPoint.Online.Proof.Rational
open Bits Cells Selection RatGame
variable {S : Type} {p : Env S} {a v u : Point S} {m n i j k w : ℕ}
  {b : Tariff.Size} {D : Band b} {x y r₀ : ℝ}

open Design
variable {D : ℕ} [NeZero D] {X : Data (Fin D)} {B : Band (Tariff.Finite.capacity X)}
  {b₀ : FixedPoint.State (Fin D)} {w₀ : View b₀} {d : Fin D} {t : (Design.scale X).Mark}
  {l : Hyp (Fin D)}

def startOf (X : Data (Fin D)) (l : Hyp (Fin D)) (d : Fin D) (t : (scale X).Mark) :=
  position X l d t*Design.S X

theorem keepSent {l' : Hyp (Fin D)} {d' : Fin D} {t' : (scale X).Mark}
    (saved : Slots X w₀ l d t a v)
    (em : Emission v (startOf X l d t) (nc X) (Design.S X) u)
    (lt : position X l' d' t' < position X l d t) (pre : Sent X w₀ a l' d' t') :
    Sent X w₀ u l' d' t' := by
  let j := startOf X l d t
  let i := startOf X l' d' t'
  have le : i+Design.S X ≤ j := by
    unfold i j startOf;rw [← Nat.succ_mul];exact Nat.mul_le_mul_right _ lt
  have lim : j+Design.S X ≤ nc X := by
    by_cases y : Design.S X = 0
    · simp [j,startOf,y]
    have A : j+(Design.S X-1) < nc X := addressBound X l d t _ (by omega)
    omega
  have cubeEq (s) (y : s ∉ sendKeys) (z : s ∉ twoNames) :
      slot (X:=X) u s l' d' t' = slot (X:=X) a s l' d' t' :=
    (em.same.heap s y _ _ _).trans (saved.old _ _ _ lt.ne s z)
  refine ⟨by rw [cubeEq _ (by decide) (by decide),pre.lo],
    by rw [cubeEq _ (by decide) (by decide),pre.hi],?_,?_⟩
  · intro k h
    have keep := em.old (2+(i+k)) (Or.inl (show 2+(i+k)<2+j by omega))
      (Or.inl (show 2+(i+k)<2+nc X+j by omega))
    exact (congrArg Rat.cast (keep.trans (saved.same.cell "1/wire" (by decide) _ _))).trans
      (pre.left k h)
  intro k h
  have keep := em.old (2+nc X+(i+k))
    (Or.inr (show 2+j+Design.S X ≤ 2+nc X+(i+k) by omega))
    (Or.inl (show 2+nc X+(i+k)<2+nc X+j by omega))
  exact (congrArg Rat.cast (keep.trans (saved.same.cell "1/wire" (by decide) _ _))).trans
    (pre.right k h)

theorem faceStep (h : Budget p X B) (const : Constants p X a)
    (g : Measured X (w₀.axis d) (B.W 0)) (width : Narrow X B w₀)
    (e : Filled X w₀ a (position X l d t) v) (f : AtFace X w₀ l d t v) :
    ∃ y, Runs p faceBlock v y ∧ num y "u" = num v "u" ∧ num y "j" = num v "j" ∧
      Filled X w₀ a (position X l d t+1) y := by
  obtain ⟨u,store,c⟩ := saveFaces h g f width
  obtain ⟨y,run,r⟩ := sendFaces h (const.frame e.same (by decide) (by decide)) f width c
  have new : Sent X w₀ y l d t := by
    refine ⟨(congrArg Rat.cast ((r.same.heap "3/low" (by decide) _ _ _).trans c.lo)).trans c.lower,
      (congrArg Rat.cast ((r.same.heap "3/high" (by decide) _ _ _).trans c.hi)).trans c.higher,
      fun i lt => (congrArg Rat.cast (r.low _ lt)).trans c.lower,
      fun i lt => (congrArg Rat.cast (r.high _ lt)).trans c.higher⟩
  refine ⟨y,(store.append (.cons run .nil)).blockRun,
    (r.same.num _ (by decide)).trans (c.same.num _ (by decide)),
    (r.same.num _ (by decide)).trans (c.same.num _ (by decide)),
    (e.same.trans (c.same.more (by decide))).trans (r.same.more (by decide)),?_,?_,?_⟩
  · exact (r.old _ (Or.inl (by omega)) (Or.inl (by omega))).trans
      ((c.same.cell "1/wire" (by decide) _ _).trans e.dim)
  · exact (congrArg Rat.cast ((r.old _ (Or.inl (by omega)) (Or.inl (by omega))).trans
      (c.same.cell "1/wire" (by decide) _ _))).trans e.fee
  intro l' d' t' lt
  rcases Nat.lt_succ_iff_lt_or_eq.mp lt with hy|hy
  · exact keepSent c r hy (e.faces l' d' t' hy)
  obtain ⟨rfl,rfl,rfl⟩ := positionInject hy
  exact new

end FixedPoint.Online.Proof.Rational
