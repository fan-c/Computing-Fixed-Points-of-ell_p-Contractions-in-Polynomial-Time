import Machine.FnFaceStep

noncomputable section
namespace FixedPoint.Online.Proof.Rational
open Bits Cells Selection RatGame
variable {S : Type} {p : Env S} {a v u : Point S} {m n i j k w : ℕ}
  {b : Tariff.Size} {D : Band b} {x y r₀ : ℝ}

open Design
variable {D : ℕ} [NeZero D] {X : Data (Fin D)} {B : Band (Tariff.Finite.capacity X)}
  {b₀ : FixedPoint.State (Fin D)} {w₀ : View b₀} {d : Fin D} {t : (Design.scale X).Mark}
  {l : Hyp (Fin D)}

structure Plan (p : Env S) (X : Data (Fin D)) (B : Band (Tariff.Finite.capacity X))
    (w : View b₀) (a : Point S) : Prop where
  budget : Budget p X B
  constants : Constants p X a
  width : Narrow X B w
  sizes : ∀ d, Measured X (w.axis d) (B.W 0)
  table : ∀ d, Table X (w.valid d) d.val a

variable (g : Plan p X B w₀ a)
include g

def faceCells := times "c" (r "marks") faceBlock
def faceRows := times "j" (r "d") faceCells
def faceHyps := times "u" (r "hyps") faceRows

theorem Plan.cells (q : Filled X w₀ a ((hypNum l*D+d.val)*marks X) v)
    (hv : num v "u" = hypNum l) (dv : num v "j" = d.val) :
    ∃ y, Runs p faceCells v y ∧ num y "u" = hypNum l ∧
      Filled X w₀ a ((hypNum l*D+d.val+1)*marks X) y := by
  have cnt : ⌊val v.mem (r "marks")⌋₊ = marks X := by
    rw [reg,q.same.num _ (by decide),g.constants.marks,Nat.floor_natCast]
  let I (i : ℕ) (u : Point S) := num u "u" = hypNum l ∧ num u "j" = d.val ∧
    Filled X w₀ a ((hypNum l*D+d.val)*marks X+i) u
  have step (i) (lt : i<marks X) (u : Point S) (z : I i u) :
      ∃ y, Runs p faceBlock (u.set "c" i) y ∧ I (i+1) y := by
    obtain ⟨t,rfl⟩ := markAt X lt
    have st := z.2.2.set (s:="c") (by decide) ((scale X).markNumber t)
    have f : AtFace X w₀ l d t (u.set "c" ((scale X).markNumber t)) :=
      ⟨z.1,z.2.1,rfl,(g.table d).copy (fun s es _ _ =>
        st.same.cell s ((by decide : ∀ s ∈ arrays, s ∉ beginKeys) s es) _ _)⟩
    obtain ⟨y,r,c,e,h⟩ := faceStep g.budget g.constants (g.sizes d) g.width st f
    exact ⟨y,r,c.trans z.1,e.trans z.2.1,h⟩
  obtain ⟨y,r,c,_,t⟩ := iterate (p:=p) (s:="c") (R:=I) cnt
    ((Tariff.Finite.fits X).marks.trans g.budget.fuel) ⟨hv,dv,q⟩ step
  rw [Nat.succ_mul];exact ⟨y,r,c,t⟩

theorem Plan.rows (q : Filled X w₀ a (hypNum l*D*marks X) v)
    (hv : num v "u" = hypNum l) :
    ∃ y, Runs p faceRows v y ∧ Filled X w₀ a ((hypNum l+1)*D*marks X) y := by
  have cnt : ⌊val v.mem (r "d")⌋₊ = D := by
    rw [reg,q.same.num _ (by decide),g.constants.d,Nat.floor_natCast,Fintype.card_fin]
  let I (i : ℕ) (u : Point S) := num u "u" = hypNum l ∧ Filled X w₀ a ((hypNum l*D+i)*marks X) u
  have step (i) (lt : i<D) (u : Point S) (z : I i u) :
      ∃ y, Runs p faceCells (u.set "j" i) y ∧ I (i+1) y :=
    g.cells (d:=⟨i,lt⟩) (l:=l) (z.2.set (by decide) _) z.1 rfl
  have lim := (Tariff.Finite.fits X).dim.trans g.budget.fuel
  rw [Fintype.card_fin] at lim
  obtain ⟨y,r,_,t⟩ := iterate (p:=p) (s:="j") (R:=I) cnt lim ⟨hv,q⟩ step
  rw [Nat.succ_mul];exact ⟨y,r,t⟩

theorem Plan.hyps (q : Filled X w₀ a 0 v) :
    ∃ y, Runs p faceHyps v y ∧ Filled X w₀ a (Fintype.card (Hyp (Fin D))*D*marks X) y := by
  have cnt : ⌊val v.mem (r "hyps")⌋₊ = Fintype.card (Hyp (Fin D)) := by
    rw [reg,q.same.num _ (by decide),g.constants.hyps,Nat.floor_natCast]
  let I (i : ℕ) (u : Point S) := Filled X w₀ a (i*D*marks X) u
  have lim : Fintype.card (Hyp (Fin D)) ≤ p.K := by
    rw [hypotheses];exact (Tariff.Finite.fits X).d.trans g.budget.fuel
  apply iterate (R:=I) cnt lim (by simpa [I])
  intro i lt u z
  obtain ⟨l,rfl⟩ := hypAt lt
  exact g.rows (l:=l) (z.set (by decide) _) rfl

end FixedPoint.Online.Proof.Rational
