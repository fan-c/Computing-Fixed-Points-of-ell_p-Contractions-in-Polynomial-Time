import FixedPoint.PaperMargin

noncomputable section
open Finset Real
namespace FixedPoint.One.Paper

variable {A J : Type} [Fintype A] [Fintype J]
namespace Plan
variable (a : Plan)

def lattice (x : J → ℝ) := ∀ j, ∃ i : ℤ, x j = (i:ℝ)*a.h

def weight (s : Sign J) (x : J → ℝ) := a.q ^ ⌊sgn s.2*x s.1/a.h⌋

omit [Fintype J] in
theorem exponent {x : J → ℝ} (hx : a.lattice x) (s : Sign J) :
    (⌊sgn s.2*x s.1/a.h⌋:ℝ) = sgn s.2*x s.1/a.h := by
  obtain ⟨i,hi⟩ := hx s.1
  have h := a.step.1.ne'
  rw [hi,← mul_assoc,mul_div_cancel_right₀ _ h]
  rcases s with ⟨_,b⟩
  cases b <;> simp [sgn,← Int.cast_neg]

omit [Fintype A] [Fintype J] in
theorem rational_moment (z : A → J → ℝ) (hz : ∀ i, a.lattice (z i)) (s : Sign J) :
    (fun i => a.weight s (z i)) = M a.η z s := by
  have hq : 0 < a.q := by unfold q;linarith [a.beta.1]
  funext i
  unfold M weight
  rw [← Real.exp_log (show 0 < a.q ^ ⌊sgn s.2*z i s.1/a.h⌋ by positivity),
      Real.log_zpow,a.exponent (hz i)]
  congr 1
  unfold η
  ring

variable [DecidableEq J]

omit [Fintype J] in
theorem moved_lattice {x : J → ℝ} (hx : a.lattice x) (s : Sign J) :
    a.lattice (move a.h x s) := by
  intro j
  obtain ⟨i,hi⟩ := hx j
  by_cases e : s.1 = j
  · refine ⟨i + (if s.2 then 1 else -1),?_⟩
    simp [move,dir,e,hi,sgn,apply_ite ((↑) : ℤ → ℝ)]
    split <;> ring
  · exact ⟨i,by simp [move,dir,e,hi]⟩

/-- LP costs with integer powers only. Denominators always use the preceding cloud. -/
def prices (c : Cloud J) (i : Sign J × c.A) :=
  ∑ s : Sign J, a.weight s (pool a.h c i) / c.μ.avg (fun k => a.weight s (c.z k))

theorem prices_eq (c : Cloud J) (h : ∀ i, a.lattice (c.z i)) :
    a.prices c = prior a.η a.h c := by
  funext i
  have f (s : Sign J) := a.rational_moment (pool a.h c) (fun k => a.moved_lattice (h k.2) k.1) s
  unfold prices prior
  apply sum_congr rfl
  intro s _
  rw [a.rational_moment c.z h,div_eq_mul_inv]
  exact congrArg (fun x => x * _) (congrFun (f s) i)

end Plan

end FixedPoint.One.Paper
