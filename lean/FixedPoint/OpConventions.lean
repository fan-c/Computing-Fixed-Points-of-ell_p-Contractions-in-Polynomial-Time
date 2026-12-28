import FixedPoint.OpSource

/-! Differences of convention in the finite branch. These lemmas concern
the value used to condition and the actual retained cells. They do not
identify the exploratory paths of two different deterministic solvers. -/
noncomputable section
open Finset
namespace FixedPoint.Review
open RatGame EAH

/-- The review note breaks a zero tie toward the lower endpoint. The
existing corner routine takes the upper endpoint in this case. -/
theorem corner_value {I A : Type} [Fintype I] [Fintype A] (B : Box I) (μ : Law A)
    (g : A → I → ℝ) :
    let u := fun i => μ.avg (fun a => g a i)
    μ.avg (fun a => ∑ i, g a i * B.corner u i) =
      μ.avg (fun a => ∑ i, g a i * (if 0 < u i then B.hi i else B.lo i)) := by
  intro u
  simp only [Law.sum,Law.right]
  refine sum_congr rfl fun i _ => ?_
  change u i * B.corner u i = u i * _
  rcases lt_trichotomy (u i) 0 with h|h|h
  · simp [Box.corner,not_le.mpr h,not_lt.mpr h.le]
  · simp [h]
  · simp [Box.corner,h,h.le]

variable {J : Type} {d : State J} {j : J} {p : Profile} {r ζ : ℝ}

/-- Retained equal marks have exactly the same adjacent cell. -/
theorem alias_span (s : Scale r ζ) (m : p.Models d j) (i k : s.Mark)
    (e : s.mark m i = s.mark m k) : s.span m i = s.span m k := by
  simp only [Scale.span,Scale.next,e]

/-- A discarded raw mark aliases the first genuine cell. -/
theorem invalid_span (s : Scale r ζ) (m : p.Models d j) (i : s.Mark)
    (e : ¬(0 ≤ s.raw m i ∧ s.raw m i < 1)) :
    ∃ k, s.mark m k = 0 ∧ s.span m i = s.span m k := by
  obtain ⟨k,h⟩ := s.zero_mark m
  exact ⟨k,h,alias_span s m i k (by rw [h];exact if_neg e)⟩

/-- The coarse design budget covers even the aliases. The exact
unbisected spans satisfy the geometric and CDF estimates directly. -/
theorem retained [Fintype J] [Nonempty J] (P : Data J) (m : p.Models d j) :
    let s := Design.scale P
    (Fintype.card s.Mark:ℝ) ≤ 4*(Design.R P:ℝ)*Design.width P ∧
    ∀ i, let C := s.span m i
         let D := max (C.a-Scale.median m) (Scale.median m-C.b)
         (C.b-C.a ≤ s.t ∨ s.t ≤ D) ∧
         (d.cdf j C.b - d.cdf j C.a) * max ((C.b-C.a)^(P.p-1)-s.t^(P.p-1)) 0
           ≤ s.ρ^((P.p-1)+1)*D^(P.p-1) := by
  intro s
  exact ⟨Design.mark_size P,fun i => ⟨s.gap m i,(s.refined m i).2⟩⟩

end FixedPoint.Review
