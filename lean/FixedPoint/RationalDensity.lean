import FixedPoint.RationalQuantile
import FixedPoint.RationalOracle

noncomputable section
open Finset Real
namespace FixedPoint.RatGame

open One.Paper
theorem abs_mem {z : ℝ} (h : z ∈ Q) : |z| ∈ Q := by
  rw [abs_eq_max_neg,max_def];split <;> rational_data

theorem indicator (p : Prop) : flag p ∈ Q := by
  by_cases h : p
  · rw [flag_yes h];exact Q.one_mem
  · rw [flag_no h];exact Q.zero_mem

namespace View
variable {J : Type} [Fintype J] {P : Data J} {s : Scale (P.p-1) P.z}
  {b : State J} {w : View b}

structure Arithmetic (s : Scale (P.p-1) P.z) (w : View b) : Prop where
  exp : P.p ∈ Q
  accuracy : P.ε ∈ Q
  width : s.ρ ∈ Q
  axis : ∀ j, Exact (w.axis j)

namespace Arithmetic
variable (h : Arithmetic s w)
include h

theorem endpoints (j : J) (i : s.Mark) :
    (w.piece s j i).a ∈ Q ∧ (w.piece s j i).b ∈ Q :=
  (h.axis j).coarse s (w.valid j) h.width i

theorem threshold (j : J) (i : s.Mark) : w.scale s j i ∈ Q := by
  have m : w.m j ∈ Q := (h.axis j).median _
  obtain ⟨l,r⟩ := h.endpoints j i
  unfold View.scale
  apply Q.mul_mem (by split <;> rational_data)
  apply pw_rational (Q.sub_mem h.exp Q.one_mem)
  unfold gap
  dsimp only
  rw [max_def];split <;> rational_data

theorem height (j : J) (e : s.Edge) : w.height s j e ∈ Q := by
  have l := h.endpoints j (w.tag s j e)
  have z := (exact_input P h.exp h.accuracy).2.2.1
  unfold View.height
  rw [max_def]
  split
  · exact Q.zero_mem
  · exact Q.sub_mem (pw_rational (Q.sub_mem h.exp Q.one_mem) (Q.sub_mem l.2 l.1) _) z

theorem mean (j : J) (e : s.Edge) : w.mean s j e ∈ Q := by
  have l := h.endpoints j (w.tag s j e)
  exact Q.mul_mem (Q.sub_mem ((h.axis j).read l.2) ((h.axis j).read l.1)) (h.height j e)

theorem knots (j : J) (x : ℝ) (hx : x ∈ w.keys s j) : x ∈ Q := by
  simp only [keys,mem_insert,mem_union,mem_image] at hx
  rcases hx with rfl|⟨e,_,rfl⟩|⟨e,_,rfl⟩|⟨e,_,rfl⟩
  · exact (h.axis j).median _
  · exact (h.axis j).fine s (w.valid j) e
  · exact (h.endpoints j (w.tag s j e)).1
  · exact (h.endpoints j (w.tag s j e)).2

variable [DecidableEq J]

theorem box (i : Key s) :
    (w.box s).lo i ∈ Q ∧ (w.box s).hi i ∈ Q := by
  have t := h.threshold i.2.1 i.2.2.1
  simp only [View.box,block]
  constructor <;> split <;> rational_data

variable (t : w.Ticket s)
  (law : ∀ i, t.μ.w i ∈ Q) (coef : ∀ i j e, t.c i j e ∈ Q)
include law coef

theorem reward (j : J) (x : ℝ) : t.reward j x ∈ Q := by
  have a : t.meanE ∈ Q := by
    apply Q.sum_mem
    intro i _
    apply Q.mul_mem (law _)
    exact Q.sum_mem fun u _ => Q.sum_mem fun e _ =>
      Q.mul_mem (abs_mem (coef i u e)) (h.mean u e)
  have f : t.ν ∈ Q := by
    have g := (exact_input P h.exp h.accuracy).2.1
    unfold Ticket.ν
    rational_data
  have c : t.residual j x ∈ Q := by
    unfold Ticket.residual Ej
    apply Q.sum_mem
    intro e _
    apply Q.mul_mem _ (Q.mul_mem (h.height j e) (indicator _))
    exact Q.sum_mem fun i _ => Q.mul_mem (law i) (abs_mem (coef i j e))
  exact Q.add_mem (Q.add_mem (indicator _) (indicator _)) (Q.div_mem c f)

theorem update (j : J) : Exact (t.push j) where
  knots x hx := (mem_union.mp hx).elim ((h.axis j).knots x) (h.knots j x)
  heights x hx := by
    apply Q.mul_mem ((h.axis j).heights x hx)
    have := h.reward t law coef j x
    rational_data

end Arithmetic
end View

end FixedPoint.RatGame
