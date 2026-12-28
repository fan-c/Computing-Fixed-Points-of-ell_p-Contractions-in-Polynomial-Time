import FixedPoint.PaperData

noncomputable section
open Finset
namespace FixedPoint.One.Paper

/-- Test uniqueness after applying a rational-linear retraction to the coordinates.
The retraction occurs only in a proof and is never used to compute a mass. -/
theorem rational_projection :
    ∃ f : ℝ →ₗ[ℚ] ℝ, (∀ x, f x ∈ Q) ∧ (∀ x ∈ Q, f x = x) ∧
      ∀ (x y : ℝ), y ∈ Q → f (x*y) = f x * y := by
  let i := Algebra.linearMap ℚ ℝ
  have h : Function.Injective i := by
    intro x y h
    exact Rat.cast_injective (α := ℝ) (by simpa [i] using h)
  obtain ⟨g,hg⟩ := i.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr h)
  refine ⟨i.comp g,fun x => ⟨g x,rfl⟩,?_,?_⟩
  · rintro _ ⟨q,rfl⟩
    change i ((g.comp i) q) = i q
    rw [hg];rfl
  · rintro x _ ⟨q,rfl⟩
    have hp := (i.comp g).map_smul q x
    simpa [Rat.smul_def,mul_comm] using hp

variable {A J : Type} [Fintype A]

theorem basic_rational (μ : Law A) (v : A → J → ℝ)
    (b : μ.Basic v) (r : ∀ i j, v i j ∈ Q)
    (h : ∀ j, μ.avg (fun i => v i j) ∈ Q) (a : A) : μ.w a ∈ Q := by
  obtain ⟨f,q,fix,mul⟩ := rational_projection
  let w := fun i : μ.Support => μ.w i.val
  let u := fun i : μ.Support => f (w i) - w i
  have hz (x : A → ℝ) (rx : ∀ i, x i ∈ Q) (hx : μ.avg x ∈ Q) :
      ∑ i : μ.Support, u i * x i.val = 0 := by
    have he := fix _ hx
    rw [← μ.sum_support] at he
    simp only [u,w,sub_mul,sum_sub_distrib,← mul _ _ (rx _),← map_sum,sub_eq_zero]
    exact he
  have key : ∑ i : μ.Support, u i • ((1:ℝ),v i.val) = 0 := by
    apply Prod.ext
    · simpa [Prod.fst_sum] using hz (fun _ => 1) (fun _ => Q.one_mem)
        (by rw [μ.const];exact Q.one_mem)
    · funext j
      simpa [Prod.snd_sum,sum_apply] using hz (fun i => v i j) (fun i => r i j) (h j)
  by_cases e : 0 < μ.w a
  · have ha := (Fintype.linearIndependent_iff.mp b) u key ⟨a,e⟩
    have g : f (μ.w a) = μ.w a := sub_eq_zero.mp ha
    rw [← g];exact q _
  · rw [le_antisymm (le_of_not_gt e) (μ.pos a)]
    exact Q.zero_mem

theorem BasicLP.always_preserves (L : BasicLP) : L.preserves := by
  intro A J _ _ v c h hv _ i
  let z := L.solve v c h
  exact basic_rational z.val v z.property.2.1 hv (fun j => by
    rw [z.property.1];exact Q.zero_mem) i

/-- Every call in the actual signed walk returns rational masses when its
rank data and transformed oracle are rational. No property of the optimizer
beyond the basic LP interface is required. -/
theorem exact_masses [Fintype J] [Nonempty J] [DecidableEq J] {P : Input J}
    (L : BasicLP) (Y : Feed P) {w : J → Axis}
    (hw : ∀ j, (w j).Rational) (hy : RationalFeed Y) {n : ℕ} (hn : n ≤ (plan P).K) :
    let z := walk (plan P) (transformed Y w) rfl Y.safe L n hn
    ∀ i, z.c.μ.w i ∈ Q :=
  law_rational L Y hw hy L.always_preserves hn

end FixedPoint.One.Paper
