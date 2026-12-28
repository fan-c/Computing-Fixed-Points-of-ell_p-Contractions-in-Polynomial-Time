import FixedPoint.Basic
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.Constructions

/-! Algorithm 2. Abstract away the geometric implementation of a central cut
and the implementation of the exact LP solver. Check the containment, strict
cut budget, dual recovery and sparsity with the actual constants. -/
noncomputable section
open Finset Real
namespace FixedPoint.EAH
variable {I A : Type} [Fintype I] [Fintype A]

structure Box (I : Type) where
  lo : I → ℝ
  hi : I → ℝ

def Box.inside (P : Box I) (x : I → ℝ) := ∀ i, P.lo i ≤ x i ∧ x i ≤ P.hi i

structure Rows (I A : Type) where
  c : A → ℝ
  g : A → I → ℝ
  bounded : ∀ a i, |g a i| ≤ 2

def Rows.u (U : Rows I A) (a : A) (x : I → ℝ) := U.c a + ∑ i, U.g a i * x i

def near (ν : ℝ) (x y : I → ℝ) : Prop := ∀ i, |x i - y i| ≤ ν

omit [Fintype A] in
theorem lipschitz (U : Rows I A) (a : A) {x y : I → ℝ} {ν : ℝ} (h : near ν x y) :
    U.u a x - U.u a y ≤ 2 * Fintype.card I * ν := by
  simp only [Rows.u, add_sub_add_left_eq_sub, ← sum_sub_distrib, ← mul_sub]
  refine (sum_le_sum (g := fun _ => 2 * ν) (fun i _ => ?_)).trans_eq (by simp; ring)
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  exact mul_le_mul (U.bounded a i) (h i) (abs_nonneg _) (by norm_num)

/-- Every accepted cut must keep its retained part of the old ellipsoid.
The index A names the complete final list of GER rows. -/
def Legal (P : Box I) (U : Rows I A) (ζ ν : ℝ)
    (before after : Set (I → ℝ)) : Prop :=
  ∃ c : I → ℝ,
    (∃ i, (∀ b, P.inside b → c i + ν ≤ b i) ∧
      ∀ y ∈ before, c i ≤ y i → y ∈ after) ∨
    (∃ i, (∀ b, P.inside b → b i + ν ≤ c i) ∧
      ∀ y ∈ before, y i ≤ c i → y ∈ after) ∨
    (∃ a b, P.inside b ∧ near ν c b ∧ U.u a b ≤ ζ ∧
      ∀ y ∈ before, U.u a c ≤ U.u a y → y ∈ after)

omit [Fintype A] in
theorem retain {P : Box I} {U : Rows I A} {ζ ν : ℝ}
    (gap : 2 * Fintype.card I * ν ≤ ζ/2)
    {x y : I → ℝ} (hx : P.inside x) (hs : ∀ a, 2*ζ ≤ U.u a x)
    (hy : near ν x y) {before after : Set (I → ℝ)}
    (cut : Legal P U ζ ν before after) (mem : y ∈ before) : y ∈ after := by
  obtain ⟨c, ⟨i,hc,h⟩ | ⟨i,hc,h⟩ | ⟨a,b,_,hb,ha,h⟩⟩ := cut
  · exact h y mem (by linarith [hc x hx, (abs_le.mp (hy i)).2])
  · exact h y mem (by linarith [hc x hx, (abs_le.mp (hy i)).1])
  · exact h y mem (by linarith [lipschitz U a hb, lipschitz U a hy, hs a])

def cutBudget (n : ℕ) (R ν : ℝ) := ⌈2 * (n:ℝ) * (n+1) * log (R/ν)⌉₊ + 1

theorem decay (n : ℕ) {R ν : ℝ} (hR : 0 < R) (hν : 0 < ν)
    (v : ℕ → ℝ) (v₀ : v 0 ≤ R^n)
    (shrink : ∀ t < cutBudget n R ν, v (t+1) ≤ v t * rexp (-1/(2*(n:ℝ)+2))) :
    v (cutBudget n R ν) < ν^n := by
  let N := cutBudget n R ν
  let a := -1 / (2*(n:ℝ)+2)
  have bound : ∀ t ≤ N, v t ≤ R^n * rexp ((t:ℝ)*a) := by
    intro t
    induction t with
    | zero => intro _; simpa using v₀
    | succ t ih =>
      intro ht
      rw [Nat.cast_succ, add_mul, one_mul, Real.exp_add, ← mul_assoc]
      exact (shrink t ht).trans
        (mul_le_mul_of_nonneg_right (ih (Nat.le_of_succ_le ht)) (Real.exp_pos _).le)
  have hN : 2 * (n:ℝ) * (n+1) * log (R/ν) < (N:ℝ) := by
    unfold N cutBudget
    rw [Nat.cast_add, Nat.cast_one]
    exact lt_of_le_of_lt (Nat.le_ceil _) (lt_add_one _)
  apply lt_of_le_of_lt (bound N le_rfl)
  rw [← Real.log_lt_log_iff (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_exp, Real.log_pow, Real.log_pow]
  rw [Real.log_div hR.ne' hν.ne'] at hN
  unfold a
  rw [← mul_div_assoc, ← lt_sub_iff_add_lt', div_lt_iff₀ (by positivity)]
  linarith

/-- The center projection tolerance from the draft. -/
def tolerance (n : ℕ) (ζ : ℝ) := ζ / (4*(n:ℝ))

theorem gap_exact {n : ℕ} (hn : 0 < n) (ζ : ℝ) :
    2*(n:ℝ)*tolerance n ζ = ζ/2 := by
  unfold tolerance
  have : 0 < (n:ℝ) := by exact_mod_cast hn
  field_simp
  ring

/-- Volumes are measured in units of the Euclidean unit ball. A body containing
a coordinate cube of radius ν contains the Euclidean ball of radius ν. -/
structure Trace (P : Box I) (U : Rows I A) (ζ ν R : ℝ) where
  body : ℕ → Set (I → ℝ)
  vol : ℕ → ℝ
  initial : ∀ x, P.inside x → ∀ y, near ν x y → y ∈ body 0
  volume0 : vol 0 ≤ R ^ Fintype.card I
  monotone : ∀ t x, (∀ y, near ν x y → y ∈ body t) → ν ^ Fintype.card I ≤ vol t
  cuts : ∀ t < cutBudget (Fintype.card I) R ν, Legal P U ζ ν (body t) (body (t+1))
  shrink : ∀ t < cutBudget (Fintype.card I) R ν,
    vol (t+1) ≤ vol t * rexp (-1/(2*(Fintype.card I:ℝ)+2))

omit [Fintype A] in
theorem no_hope {P : Box I} {U : Rows I A} {ζ ν R : ℝ}
    (hR : 0 < R) (hν : 0 < ν) (gap : 2 * Fintype.card I * ν ≤ ζ/2)
    (tr : Trace P U ζ ν R) (x : I → ℝ) (hx : P.inside x) :
    ¬ ∀ a, 2*ζ ≤ U.u a x := by
  intro hs
  let N := cutBudget (Fintype.card I) R ν
  have alive : ∀ t ≤ N, ∀ y, near ν x y → y ∈ tr.body t := by
    intro t
    induction t with
    | zero => exact fun _ => tr.initial x hx
    | succ t ih =>
      intro ht y hy
      exact retain gap hx hs hy (tr.cuts t ht) (ih (Nat.le_of_succ_le ht) y hy)
  exact (decay _ hR hν tr.vol tr.volume0 tr.shrink).not_ge (tr.monotone N x (alive N le_rfl))

/-- Standard primal and dual witness returned by the exact LP primitive.
The last field is basicness restricted to the positive response columns. -/
structure LP (P : Box I) (U : Rows I A) where
  b : I → ℝ
  s : ℝ
  feasible : P.inside b
  rows : ∀ a, s ≤ U.u a b
  μ : Law A
  plus : I → ℝ
  minus : I → ℝ
  ppos : ∀ i, 0 ≤ plus i
  mpos : ∀ i, 0 ≤ minus i
  balance : ∀ i, μ.avg (fun a => U.g a i) = plus i - minus i
  strong : μ.avg U.c + ∑ i, (P.hi i * plus i - P.lo i * minus i) = s
  basic : LinearIndependent ℝ (fun a : {a // 0 < μ.w a} => ((1:ℝ), U.g a.1))

variable {P : Box I} {U : Rows I A}

theorem LP.payoff (lp : LP P U) (x : I → ℝ) (hx : P.inside x) :
    lp.μ.avg (fun a => U.u a x) ≤ lp.s := by
  rw [← lp.strong]
  simp only [Rows.u, Law.add, Law.sum, Law.right, lp.balance]
  apply add_le_add le_rfl
  apply sum_le_sum
  intro i _
  linarith [mul_le_mul_of_nonneg_right (hx i).1 (lp.mpos i),
    mul_le_mul_of_nonneg_right (hx i).2 (lp.ppos i)]

theorem LP.sparse (lp : LP P U) :
    Fintype.card {a // 0 < lp.μ.w a} ≤ Fintype.card I + 1 := by
  simpa [Module.finrank_prod, Module.finrank_pi, Nat.add_comm] using
    lp.basic.fintype_card_le_finrank

theorem recover {ζ ν R : ℝ} (hR : 0 < R) (hν : 0 < ν)
    (gap : 2 * Fintype.card I * ν ≤ ζ/2) (tr : Trace P U ζ ν R) (lp : LP P U) :
    Fintype.card {a // 0 < lp.μ.w a} ≤ Fintype.card I + 1 ∧
    ∀ x, P.inside x → lp.μ.avg (fun a => U.u a x) ≤ 2*ζ := by
  refine ⟨lp.sparse, fun x hx => (lp.payoff x hx).trans ?_⟩
  by_contra! hs
  exact no_hope hR hν gap tr lp.b lp.feasible fun a => hs.le.trans (lp.rows a)

end FixedPoint.EAH
