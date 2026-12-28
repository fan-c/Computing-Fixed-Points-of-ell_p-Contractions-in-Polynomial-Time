import FixedPoint.RationalSamples

noncomputable section
open Finset Real
namespace FixedPoint.RatGame.View

open EAH One.Paper
variable {J : Type} [Fintype J] [Nonempty J] [DecidableEq J] {P : Data J}
  {s : Scale (P.p-1) P.z} {b : State J} {w : View b}

def good (s : Scale (P.p-1) P.z) (w : View b) (t : w.Move s) :=
  ∀ j e, t.info.c j e ∈ Q

namespace Arithmetic
variable (h : Arithmetic s w)
include h

omit [Nonempty J] [DecidableEq J] in
theorem points (j : J) (e : s.Edge) : w.v s j e ∈ Q :=
  (h.axis j).fine s (w.valid j) e

omit [Nonempty J] [DecidableEq J] in
theorem feature (j : J) (e : s.Edge) (i : s.shape.Key) : w.φ s j e i ∈ Q := by
  have f := h.endpoints j (w.tag s j e)
  exact Local.entry s.shape (w.C s j e) f (Q.sub_mem h.exp Q.one_mem)
    (Local.encode s.shape _ f _ (h.points j e)) i

omit [Nonempty J] in
theorem row (t : w.Move s) (g : good s w t) : RationalRow (w.rows s) t := by
  constructor
  · exact Q.mul_mem (by rational_data) (Q.sum_mem fun j _ => Q.sum_mem fun e _ =>
      Q.mul_mem (abs_mem (g j e)) (h.mean j e))
  intro i
  simp only [rows]
  split
  · apply Q.sum_mem
    intro e _
    split
    · exact Q.mul_mem (g _ e) (h.feature _ _ _)
    · exact Q.zero_mem
  · exact Q.zero_mem

variable (a : RationalData P) {O : Engine} (o : O.rational) (budget : Enough s)
include a o

theorem response (x : Key s → ℝ) (hx : (w.box s).inside x) :
    Sum.elim hit (fun z => good s w z.val ∧ RationalRow (w.rows s) z.val)
      (w.answer s budget O x hx).val := by
  let k := (w.choose s budget x hx (w.table s x) rfl).val
  let v := w.v s
  let hv := fun j => s.inside (w.valid j)
  let y := Inner.play s.shape v hv (cube s k) (w.proper s k) O
  have cert : Sum.elim hit (Inner.certQ v (cube s k)) y.val :=
    Inner.playQ _ _ _ _ _ a h.points o
  simp only [answer,Paid.map,Paid.resize]
  generalize y.val = u at cert ⊢
  cases u with
  | inl z => exact cert
  | inr t => exact ⟨cert,h.row _ cert⟩

theorem play (budget : Enough s) :
    Pass hit (good s w) (w.play s budget O).val := by
  classical
  exact o .coarse (fun i => (w.limits s i.1 i.2).2.1) (w.answer s budget O)
    (le_max_right _ _) (le_max_right _ _) P.fp P.fs
    (fun i => ⟨(w.limits s i.1 i.2).1,(w.limits s i.1 i.2).2.2⟩)
    hit (good s w) a.fee h.box (fun x hx _ => h.response a o budget x hx)

end Arithmetic

end FixedPoint.RatGame.View
