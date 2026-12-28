import FixedPoint.EAH

/-! Interface tying a finite recovered game law to a sequence of cuts and a
primal/dual solution. The maps allow repeated rows, padding and reindexing. -/
noncomputable section
namespace FixedPoint
open EAH

variable {A Q : Type} [Fintype A]


theorem Law.congr_pos (μ : Law A) {f g : A → ℝ} (h : ∀ i, 0 < μ.w i → f i = g i) :
    μ.avg f = μ.avg g := by
  apply Finset.sum_congr rfl
  intro i _
  rcases (μ.pos i).eq_or_lt with hi|hi
  · rw [← hi,zero_mul,zero_mul]
  · rw [h i hi]

theorem Law.support_push {B : Type} [Fintype B] {μ : Law A} {ν : Law B}
    {m : A → B} (law : ∀ f, ν.avg f = μ.avg (fun i => f (m i)))
    {i : A} (hi : 0 < μ.w i) : 0 < ν.w (m i) := by
  classical
  have eq := law (fun b => if b = m i then 1 else 0)
  simp only [avg, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true] at eq
  rw [eq]
  exact Finset.sum_pos' (fun j _ => by split <;> simp [μ.pos]) ⟨i,Finset.mem_univ _, by simpa using hi⟩

/-- A witness to the two ways Algorithm 2 returns a distribution.
For the LP branch each feasible test is encoded by a point of the hope box.
No conclusion about the optimal value is assumed. -/
inductive Recovered (ζ : ℝ) (μ : Law A) (u : A → Q → ℝ) : Prop
  | immediate (a : A) (dirac : ∀ f, μ.avg f = f a) (good : ∀ q, u a q ≤ ζ)
  | cuts {I C : Type} [Fintype I] [Fintype C] {P : Box I} {U : Rows I C} {ν R : ℝ}
      (hR : 0 < R) (hν : 0 < ν) (gap : 2 * Fintype.card I * ν ≤ ζ/2)
      (tr : Trace P U ζ ν R) (lp : LP P U) (move : C → A)
      (law : ∀ f, μ.avg f = lp.μ.avg (fun k => f (move k)))
      (encode : ∀ q, ∃ x, P.inside x ∧ ∀ k, 0 < lp.μ.w k → U.u k x = u (move k) q)

theorem Recovered.bound {ζ : ℝ} {μ : Law A} {u : A → Q → ℝ}
    (r : Recovered ζ μ u) (hz : 0 ≤ ζ) (q : Q) : μ.avg (fun a => u a q) ≤ 2*ζ := by
  cases r with
  | immediate a ha hg => rw [ha]; linarith [hg q]
  | cuts hR hν gap tr lp move law encode =>
    obtain ⟨x,hx,eq⟩ := encode q
    have h := (recover hR hν gap tr lp).2 x hx
    rw [law]
    exact (lp.μ.congr_pos (fun k hk => (eq k hk).symm)).le.trans h

theorem Recovered.map {B D : Type} [Fintype B] {ζ : ℝ}
    {μ : Law A} {ν : Law B} {u : A → Q → ℝ} {v : B → D → ℝ}
    (r : Recovered ζ μ u) (m : A → B) (law : ∀ f, ν.avg f = μ.avg (fun i => f (m i)))
    (lift : ∀ d, ∃ q, ∀ i, 0 < μ.w i → u i q = v (m i) d) :
    Recovered ζ ν v := by
  cases r with
  | immediate a ha hg =>
    refine .immediate (m a) (fun f => (law f).trans (ha _)) (fun d => ?_)
    obtain ⟨q,h⟩ := lift d
    have ha' : 0 < μ.w a := by
      classical
      simpa [Law.avg] using (show 0 < μ.avg (fun i => if i = a then 1 else 0) by rw [ha]; simp)
    exact (h a ha').symm.le.trans (hg q)
  | cuts hR hν gap tr lp move kept encode =>
    refine .cuts hR hν gap tr lp (m ∘ move) (fun f => (law f).trans (kept _)) ?_
    intro d
    obtain ⟨q,h⟩ := lift d
    obtain ⟨x,hx,eq⟩ := encode q
    exact ⟨x,hx,fun i hi => (eq i hi).trans (h _ (Law.support_push kept hi))⟩

def joint {H B : Type} [Fintype H] [Fintype B] (π : Law H) (μ : H → Law B) : Law (H × B) where
  w a := π.w a.1 * (μ a.1).w a.2
  pos a := mul_nonneg (π.pos _) ((μ _).pos _)
  total := by rw [Fintype.sum_prod_type]; simp [← Finset.mul_sum, Law.total]

theorem joint_avg {H B : Type} [Fintype H] [Fintype B]
    (π : Law H) (μ : H → Law B) (u : H × B → ℝ) :
    (joint π μ).avg u = π.avg (fun h => (μ h).avg (fun b => u (h,b))) := by
  simp only [Law.avg, joint, Fintype.sum_prod_type, Finset.mul_sum, mul_assoc]

end FixedPoint
