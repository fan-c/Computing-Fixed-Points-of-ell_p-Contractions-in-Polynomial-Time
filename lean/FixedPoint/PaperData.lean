import FixedPoint.PaperResult

noncomputable section
open Finset Real
namespace FixedPoint.One.Paper

variable {J : Type} [Fintype J] [Nonempty J] [DecidableEq J] {P : Input J}
  (L : BasicLP) (Y : Feed P)

variable {w : J → Axis} {n : ℕ}

/-- Ordinary rational basic-optimum contract. It says nothing about the fixed point. -/
def BasicLP.preserves := ∀ {A D : Type} [Fintype A] [Fintype D]
    (v : A → D → ℝ) (c : A → ℝ) (h),
    (∀ i j, v i j ∈ Q) → (∀ i, c i ∈ Q) → ∀ i, (L.solve v c h).val.w i ∈ Q

omit [DecidableEq J] in
theorem rows_rational (hw : ∀ j, (w j).Rational) (hy : RationalFeed Y)
    {z : J → ℝ} (hz : (plan P).lattice z) (k : ℕ) (j : J) :
    residual (transformed Y w) ((plan P).time k) z j ∈ Q := by
  have x := rational_x hw hz
  have h := hy _ (physical_cube w z) x j
  have g := (hw j).cdf _ (x j)
  have y := rational_z hz j
  have a := rational_h P
  have d : (plan P).d ∈ Q := by simp [plan]
  simp only [residual,transformed,Plan.time]
  rational_data

theorem prices_rational (c : Cloud J) (hc : ∀ i, c.μ.w i ∈ Q) (i : Sign J × c.A) :
    (plan P).prices c i ∈ Q := by
  have d : (plan P).d ∈ Q := by simp [plan]
  have a (s : Sign J) (x : J → ℝ) : (plan P).weight s x ∈ Q := by
    unfold Plan.weight Plan.q Plan.β
    rational_data
  apply Q.sum_mem
  intro s _
  apply Q.div_mem (a _ _)
  exact Q.sum_mem fun u _ => Q.mul_mem (hc u) (a _ _)

theorem law_rational (hw : ∀ j, (w j).Rational) (hy : RationalFeed Y)
    (hl : L.preserves) (hn : n ≤ (plan P).K) :
    let z := walk (plan P) (transformed Y w) rfl Y.safe L n hn
    ∀ i, z.c.μ.w i ∈ Q := by
  induction n with
  | zero => exact fun _ => Q.one_mem
  | succ n ih =>
    let z := walk (plan P) (transformed Y w) rfl Y.safe L n (by omega)
    intro a i
    have hh := (plan P).sufficient (show n < (plan P).K from hn) Y.safe
    obtain ⟨x,y,_⟩ := (plan P).advance n
    obtain ⟨m,hm⟩ := feasible (transformed Y w) (plan P).step.1 z.c.μ z.c.z x y hh z.balance
    exact hl (fun u => residual (transformed Y w) ((plan P).time (n+1))
        (pool (plan P).h z.c u)) ((plan P).prices z.c)
      ⟨joint m (fun _ => z.c.μ),fun j => (joint_avg _ _ _).trans (hm j)⟩
      (fun u => rows_rational Y hw hy ((plan P).moved_lattice (z.grid u.2) u.1) _)
      (prices_rational z.c (ih (by omega))) i.val

end FixedPoint.One.Paper
