import FixedPoint.OpSigned

noncomputable section
namespace FixedPoint.Tariff.Signed
open One One.Paper Finset

variable {A K J : Type} [Fintype A] [Fintype K] [Fintype J]

omit [Fintype J] in
/-- A basic optimum on a repeated list induces a basic optimum on
the distinct labels. Each positive column retains exactly its mass. -/
theorem merge {μ : Law A} (l : A → K) (cover : Function.Surjective l)
    (v : K → J → ℝ) (c : K → ℝ)
    (balance : ∀ j, μ.avg (fun i => v (l i) j) = 0)
    (basic : μ.Basic (v ∘ l))
    (optimal : ∀ ν : Law A, (∀ j, ν.avg (fun i => v (l i) j) = 0) →
      μ.avg (c ∘ l) ≤ ν.avg (c ∘ l)) :
    ∃ σ : Law K, (∀ f, σ.avg f = μ.avg (f ∘ l)) ∧
      (∀ i : μ.Support, σ.w (l i.val) = μ.w i.val) ∧
      (∀ j, σ.avg (fun k => v k j) = 0) ∧ σ.Basic v ∧
      ∀ π : Law K, (∀ j, π.avg (fun k => v k j) = 0) → σ.avg c ≤ π.avg c := by
  classical
  let f := fun i : μ.Support => l i.val
  have inj : Function.Injective f := by
    intro i j e
    apply (show LinearIndependent ℝ _ from basic).injective
    exact Prod.ext rfl (congrArg v e)
  obtain ⟨σ,law,hit⟩ := μ.onSupport.push f
  have g (a) : σ.avg a = μ.avg (a ∘ l) := (law a).trans (μ.sum_support (a ∘ l))
  refine ⟨σ,g,?_,fun j => (g _).trans (balance j),?_,?_⟩
  · intro i
    have e := law (fun k => if k = f i then 1 else 0)
    simpa [Law.avg,inj.eq_iff,Law.onSupport] using e
  · choose t ht using fun i : σ.Support => hit i.val i.property
    have t_inj : Function.Injective t := by
      intro i j e
      exact Subtype.ext ((ht i).symm.trans ((congrArg f e).trans (ht j)))
    have h := (show LinearIndependent ℝ _ from basic).comp t t_inj
    suffices e : (fun i : σ.Support => ((1:ℝ),v i.val)) =
        ((fun a : μ.Support => ((1:ℝ),v (f a))) ∘ t) by
      rw [Law.Basic,e]
      exact h
    funext i
    exact Prod.ext rfl (congrArg v (ht i).symm)
  · intro π eq
    choose u hu using cover
    obtain ⟨ν,back,_⟩ := π.push u
    have h (a : K → ℝ) : ν.avg (a ∘ l) = π.avg a := by
      rw [back];simp only [Function.comp_apply,hu]
    rw [g,← h c]
    exact optimal ν (fun j => (h (fun k => v k j)).trans (eq j))

variable [DecidableEq J] (a : Plan) (c : Cloud J) (z : K → J → ℝ)

def sitePrice (k : K) :=
  ∑ s : Sign J, a.weight s (z k) / c.μ.avg (fun i => a.weight s (c.z i))

def tangent (μ : Law K) :=
  -2*(Fintype.card J:ℝ) +
    ∑ s : Sign J, μ.avg (fun k => a.weight s (z k)) / c.μ.avg (fun i => a.weight s (c.z i))

omit [DecidableEq J] in
theorem expand (μ : Law K) :
    tangent a c z μ = -2*(Fintype.card J:ℝ) + μ.avg (sitePrice a c z) := by
  unfold tangent sitePrice Law.avg
  simp only [mul_sum,← mul_div_assoc,sum_div]
  rw [sum_comm]

/-- The optimized quantity in the signed note, including its constant,
for any enumeration of the distinct candidate positions. -/
theorem distinct_sites (o : Operator J) (T : ℝ) (L : BasicLP)
    (l : Sign J × c.A → K) (onto : Function.Surjective l)
    (sites : ∀ i, z (l i) = One.pool a.h c i)
    (ok : ∃ μ : Law (Sign J × c.A), One.Paper.balanced o T μ (One.pool a.h c)) :
    let μ := (L.solve (fun i => One.Paper.residual o T (One.pool a.h c i)) (a.prices c) ok).val
    ∃ σ : Law K, (∀ f, σ.avg f = μ.avg (f ∘ l)) ∧
      (∀ i : μ.Support, σ.w (l i.val) = μ.w i.val) ∧
      One.Paper.balanced o T σ z ∧ σ.Basic (fun k => One.Paper.residual o T (z k)) ∧
      ∀ π : Law K, One.Paper.balanced o T π z → tangent a c z σ ≤ tangent a c z π := by
  let b := L.solve (fun i => One.Paper.residual o T (One.pool a.h c i)) (a.prices c) ok
  intro μ
  let v := fun k => One.Paper.residual o T (z k)
  have hv : v ∘ l = (fun i => One.Paper.residual o T (One.pool a.h c i)) := by
    funext i
    simp only [Function.comp_apply,v,sites]
  have hp : sitePrice a c z ∘ l = a.prices c := by
    funext i
    simp only [Function.comp_apply,sitePrice,Plan.prices,sites]
  have hb (ν : Law (Sign J × c.A)) :
      (∀ j, ν.avg (fun i => v (l i) j) = 0) ↔ One.Paper.balanced o T ν (One.pool a.h c) := by
    simp only [v,sites,One.Paper.balanced]
  obtain ⟨σ,e,g,h,r,k⟩ := merge (μ:=μ) l onto v (sitePrice a c z)
    ((hb μ).mpr b.property.1) (by rw [hv];exact b.property.2.1)
    (fun ν f => by rw [hp];exact b.property.2.2 ν ((hb ν).mp f))
  refine ⟨σ,e,g,h,r,fun π t => ?_⟩
  rw [expand,expand]
  exact add_le_add le_rfl (k π t)

end FixedPoint.Tariff.Signed
