import Machine.FnInterpolation

noncomputable section
namespace FixedPoint.Online.Proof.Rational
open Bits Cells Selection RatGame
variable {S : Type} {p : Env S} {a v u : Point S} {m n i j k w : ℕ}
  {b : Tariff.Size} {D : Band b} {x y r₀ : ℝ}

open Draft
variable {ζ : ℝ} {s : Shape r₀ ζ} {C : Span}

theorem vertexCongr (s : Shape r₀ ζ) (C : Span) {x y : ℝ} (hx : C.mem x) (hy : C.mem y)
    (e : x = y) : s.vertex C x hx = s.vertex C y hy := by subst y;rfl

theorem equalNode (e : s.nodeI C i = s.nodeI C j) : s.φ₀I C i = s.φ₀I C j :=
  vertexCongr s C _ _ e

theorem tieLeft (u : s.Site) (e : s.xI C u = s.nodeI C u.i) :
    s.φI C u = s.φ₀I C u.i := by
  have z : u.t*(s.nodeI C (u.i+1)-s.nodeI C u.i)=0 := by
    unfold Shape.xI mix at e;linear_combination e
  rcases mul_eq_zero.mp z with z|z
  · funext k;simp [Shape.φI,mix,z]
  · funext k;rw [Shape.φI,equalNode (sub_eq_zero.mp z),mix];ring

theorem tieRight (u : s.Site) (e : s.xI C u = s.nodeI C (u.i+1)) :
    s.φI C u = s.φ₀I C (u.i+1) := by
  have z : (1-u.t)*(s.nodeI C u.i-s.nodeI C (u.i+1))=0 := by
    unfold Shape.xI mix at e;linear_combination e
  rcases mul_eq_zero.mp z with z|z
  · funext k;simp [Shape.φI,mix,← sub_eq_zero.mp z]
  · funext k;rw [Shape.φI,equalNode (sub_eq_zero.mp z),mix];ring

theorem orderedTie (u v : s.Site) (e : s.xI C u = s.xI C v) (lt : u.i < v.i) :
    s.φI C u = s.φI C v := by
  have monotone : Monotone (s.nodeI C) := monotone_nat_of_le_succ fun i => (s.adjacentI C i).1
  have a := monotone (show u.i+1 ≤ v.i from lt)
  have b := (s.betweenI C u).2
  have c := (s.betweenI C v).1
  have h : s.xI C u = s.nodeI C (u.i+1) := le_antisymm b (a.trans (c.trans e.ge))
  have k : s.xI C v = s.nodeI C v.i := le_antisymm (e.ge.trans (b.trans a)) c
  rw [tieRight u h,tieLeft v k,equalNode (h.symm.trans (e.trans k))]

theorem featureUnique (u v : s.Site) (e : s.xI C u = s.xI C v) :
    s.φI C u = s.φI C v := by
  rcases lt_trichotomy u.i v.i with h|h|h
  · exact orderedTie u v e h
  · have eq : (u.t-v.t)*(s.nodeI C (v.i+1)-s.nodeI C v.i)=0 := by
      unfold Shape.xI mix at e
      rw [h] at e
      linear_combination e
    rcases mul_eq_zero.mp eq with q|q
    · funext k;rw [Shape.φI,Shape.φI,h,sub_eq_zero.mp q]
    · funext k;rw [Shape.φI,Shape.φI,h,equalNode (sub_eq_zero.mp q),mix,mix];ring
  · exact (orderedTie v u e.symm h).symm

end FixedPoint.Online.Proof.Rational
