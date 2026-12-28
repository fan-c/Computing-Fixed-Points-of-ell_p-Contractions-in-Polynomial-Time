import FixedPoint.PaperSchedule

noncomputable section
open Finset Real
namespace FixedPoint.One.Paper

variable {A J : Type} [Fintype A] [Fintype J]

/-- The map of the homotopy theorem, defined on the whole space. -/
structure Operator (J : Type) [Fintype J] where
  eval : (J → ℝ) → J → ℝ
  cube : ∀ z, InCube (eval z)
  tolerance : ℝ
  lip : ∀ x y, dist₁ (eval x) (eval y) ≤ dist₁ x y + 2*tolerance

def residual (o : Operator J) (t : ℝ) (z : J → ℝ) (j : J) := t*o.eval z j-z j
def balanced (o : Operator J) (t : ℝ) (μ : Law A) (z : A → J → ℝ) :=
  ∀ j, μ.avg (fun i => residual o t (z i) j) = 0

/-- Ordinary equality-form LP primitive returning a basic minimum as
required by line LP. No dependence on the proof of feasibility. -/
structure BasicLP where
  solve : ∀ {A J : Type} [Fintype A] [Fintype J] (v : A → J → ℝ) (c : A → ℝ),
    (∃ μ : Law A, ∀ j, μ.avg (fun i => v i j) = 0) →
      {μ : Law A // (∀ j, μ.avg (fun i => v i j) = 0) ∧ μ.Basic v ∧
        ∀ ν : Law A, (∀ j, ν.avg (fun i => v i j) = 0) → μ.avg c ≤ ν.avg c}

/-- An implementation from ordinary optima costs 1 + #columns LP calls.
In the basic-LP model the primitive above costs one call. -/
def fromSolver (L : Simplex.Solver) : BasicLP where
  solve := by
    intro A J _ _ v c h
    let D : Simplex.Data A J := ⟨v,fun _ => 0,fun _ => 0,0⟩
    have f (μ : Law A) (e : ∀ j, μ.avg (fun i => v i j) = 0) : D.feasible univ μ :=
      ⟨⟨e,(μ.const 0).le⟩,subset_univ _⟩
    let μ := L.solve D univ c (by obtain ⟨μ,e⟩ := h;exact ⟨μ,f _ e⟩)
    let E : Simplex.Data A J := ⟨v,fun _ => 0,c,μ.val.avg c⟩
    let x : {σ // E.valid σ} := ⟨μ.val,μ.property.1.1.1,le_rfl⟩
    let y := Simplex.prune L E x
    exact ⟨y.val,y.property.1,Simplex.prune_basic L E x,
      fun ν e => y.property.2.trans (μ.property.2 _ (f _ e))⟩

variable [Nonempty J] [DecidableEq J]

theorem feasible (o : Operator J) {h t T : ℝ} (hh : 0 < h) (μ : Law A) (z : A → J → ℝ)
    (ht : 0 ≤ t) (hl : t ≤ T) (hb : (Fintype.card J:ℝ)*(T-t) + 2*T*o.tolerance ≤ h*(1-T))
    (bal : balanced o t μ z) :
    ∃ mix : Law (Sign J), ∀ j, mix.avg (fun s =>
      μ.avg (fun i => residual o T (move h (z i) s) j)) = 0 := by
  refine Law.feasible (fun s j => μ.avg (fun i => residual o T (move h (z i) s) j)) ?_
  intro u
  obtain ⟨s,hu,he⟩ := direction u
  have hT := ht.trans hl
  have hle (i : A) :
      ∑ j, (residual o T (move h (z i) s) j - residual o t (z i) j)*u j ≤ 0 := by
    let v := move h (z i) s
    have h₁ := o.lip v (z i)
    rw [show dist₁ v (z i) = h from moved hh _ _] at h₁
    have h₂ : dist₁ (o.eval (z i)) 0 ≤ (Fintype.card J:ℝ) := by
      simpa [dist₁] using (sum_le_sum (s := univ) (g := fun _ : J => (1:ℝ))
        (fun j _ => show |o.eval (z i) j - (0:J → ℝ) j| ≤ 1 by
          simpa [abs_of_nonneg (o.cube (z i) j).1] using (o.cube (z i) j).2))
    have hv : T*dist₁ (o.eval v) (o.eval (z i)) + (T-t)*dist₁ (o.eval (z i)) 0 ≤ h := by
      have ha := mul_le_mul_of_nonneg_left h₁ hT
      have hc := mul_le_mul_of_nonneg_left h₂ (sub_nonneg.mpr hl)
      linarith
    have eq (j) : (residual o T (move h (z i) s) j - residual o t (z i) j)*u j =
        T*((o.eval v j-o.eval (z i) j)*u j)+(T-t)*((o.eval (z i) j-(0:J → ℝ) j)*u j)-
          h*(dir s j*u j) := by
      unfold residual; change (T*o.eval v j - (z i j + h*dir s j) - _) * _ = _
      rw [Pi.zero_apply];ring
    simp_rw [eq]
    rw [sum_sub_distrib,sum_add_distrib,← mul_sum,← mul_sum,← mul_sum,he]
    linarith [mul_le_mul_of_nonneg_left (dual_bound u hu (o.eval v) (o.eval (z i))) hT,
      mul_le_mul_of_nonneg_left (dual_bound u hu (o.eval (z i)) 0) (sub_nonneg.mpr hl),
      mul_le_mul_of_nonneg_right hv (abs_nonneg (u s.1))]
  refine ⟨s,?_⟩
  unfold balanced at bal
  have hm := μ.le hle
  simpa only [Law.sum,Law.right,Law.sub,bal,sub_zero] using hm



end FixedPoint.One.Paper
