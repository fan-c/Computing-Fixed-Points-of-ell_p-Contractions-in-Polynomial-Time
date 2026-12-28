import FixedPoint.Sparsify
import FixedPoint.Standard

/-! Strong duality for the actual box LP. At a maximizing point the
convex hull of the active gradients meets the outward normal cone. -/
noncomputable section
open Finset Filter Topology
namespace FixedPoint.EAH

variable {I A : Type} [Fintype I] [Fintype A] (P : Box I) (U : Rows I A)

def normals (x : I → ℝ) : Set (I → ℝ) :=
  {y | ∀ i, (P.lo i < x i → 0 ≤ y i) ∧ (x i < P.hi i → y i ≤ 0)}

omit [Fintype I] in
theorem normal_closed (x : I → ℝ) : IsClosed (normals P x) := by
  simp only [normals, Set.setOf_forall, Set.setOf_and]
  exact isClosed_iInter fun i => IsClosed.inter
    (isClosed_iInter fun _ => isClosed_le continuous_const (continuous_apply i))
    (isClosed_iInter fun _ => isClosed_le (continuous_apply i) continuous_const)

omit [Fintype I] in
theorem normal_convex (x : I → ℝ) : Convex ℝ (normals P x) := by
  intro y hy z hz a b ha hb _ i
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  exact ⟨fun h => add_nonneg (mul_nonneg ha ((hy i).1 h)) (mul_nonneg hb ((hz i).1 h)),
    fun h => add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha ((hy i).2 h))
      (mul_nonpos_of_nonneg_of_nonpos hb ((hz i).2 h))⟩

theorem ascent {x : I → ℝ} (s : Set (I → ℝ)) (hs : Convex ℝ s) (hc : IsCompact s)
    (h : Disjoint (normals P x) s) :
    ∃ d : I → ℝ, (∀ i, (x i = P.lo i → 0 ≤ d i) ∧ (x i = P.hi i → d i ≤ 0)) ∧
      ∀ y ∈ s, 0 < ∑ i, y i * d i := by
  classical
  obtain ⟨l,a,b,hl,hab,hr⟩ := geometric_hahn_banach_closed_compact
    (normal_convex P x) (normal_closed P x) hs hc h
  have ha : 0 < a := by simpa using hl 0 (fun i => ⟨fun _ => le_rfl,fun _ => le_rfl⟩)
  obtain ⟨d,hd⟩ := Law.functional l
  refine ⟨d,fun i => ?_,fun y hy => by rw [← hd]; exact ha.trans (hab.trans (hr y hy))⟩
  have test (t : ℝ) (e : P.lo i < x i → 0 ≤ t) (f : x i < P.hi i → t ≤ 0) : t*d i < a := by
    let y := fun j => if i = j then t else 0
    have h' : y ∈ normals P x := by
      intro j
      by_cases hij : i = j
      · subst j;simpa [y] using And.intro e f
      · simp [y,hij]
    have ht := hl y h'
    simpa [hd,y,ite_mul] using ht
  constructor
  · intro hx
    by_contra! hh
    exact (test (a/d i) (by simp [hx]) (fun _ => div_nonpos_of_nonneg_of_nonpos ha.le hh.le)).ne
      (div_mul_cancel₀ a hh.ne)
  · intro hx
    by_contra! hh
    exact (test (a/d i) (fun _ => (div_pos ha hh).le) (by simp [hx])).ne (div_mul_cancel₀ a hh.ne')

theorem improvement {x d : I → ℝ} (hx : P.inside x)
    (hd : ∀ i, (x i = P.lo i → 0 ≤ d i) ∧ (x i = P.hi i → d i ≤ 0))
    {s : ℝ} (h : ∀ a, s ≤ U.u a x)
    (positive : ∀ a, U.u a x = s → 0 < ∑ i, U.g a i*d i) :
    ∃ y, P.inside y ∧ ∀ a, s < U.u a y := by
  let y := fun t i => x i + t*d i
  have tp : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  have inside : ∀ᶠ t in 𝓝[>] (0:ℝ), P.inside (y t) := by
    refine eventually_all.mpr fun i => Eventually.and ?_ ?_
    · rcases (hx i).1.eq_or_lt with e|e
      · exact tp.mono fun t ht => e.le.trans (le_add_of_nonneg_right (mul_nonneg ht.le ((hd i).1 e.symm)))
      · have H : ∀ᶠ t in 𝓝 (0:ℝ), P.lo i < y t i :=
          continuousAt_const.eventually_lt (by unfold y;fun_prop) (by simpa [y] using e)
        exact (H.filter_mono nhdsWithin_le_nhds).mono fun _ he => he.le
    · rcases (hx i).2.eq_or_lt with e|e
      · exact tp.mono fun t ht =>
          (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos ht.le ((hd i).2 e))).trans e.le
      · have H : ∀ᶠ t in 𝓝 (0:ℝ), y t i < P.hi i :=
          ContinuousAt.eventually_lt (by unfold y;fun_prop) continuousAt_const (by simpa [y] using e)
        exact (H.filter_mono nhdsWithin_le_nhds).mono fun _ he => he.le
  have gain : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ a, s < U.u a (y t) := by
    refine eventually_all.mpr fun a => ?_
    rcases (h a).eq_or_lt with e|e
    · apply tp.mono
      intro t ht
      have eq : U.u a (y t) = U.u a x + t * ∑ i, U.g a i*d i := by
        simp only [Rows.u,y,mul_add,mul_sum,sum_add_distrib,add_assoc,mul_left_comm t]
      rw [eq,e]
      exact lt_add_of_pos_right _ (mul_pos ht (positive _ e.symm))
    · have H : ∀ᶠ t in 𝓝 (0:ℝ), s < U.u a (y t) :=
        continuousAt_const.eventually_lt (by unfold Rows.u y;fun_prop)
          (by simpa [y,Rows.u] using e)
      exact H.filter_mono nhdsWithin_le_nhds
  obtain ⟨t,h₁,h₂⟩ := (inside.and gain).exists
  exact ⟨y t,h₁,h₂⟩

theorem optimal [Nonempty A] (valid : ∀ i, P.lo i ≤ P.hi i) :
    ∃ x s, P.inside x ∧ (∀ a, s ≤ U.u a x) ∧
      ∃ z ∈ normals P x, z ∈ convexHull ℝ (U.g '' {a | U.u a x = s}) := by
  let f := univ.inf' univ_nonempty U.u
  have hc : Continuous f := Continuous.finset_inf' _ (fun i _ => by unfold Rows.u;fun_prop)
  obtain ⟨x,hx,hm⟩ := (isCompact_Icc (a := P.lo) (b := P.hi)).exists_isMaxOn
    (Set.nonempty_Icc.mpr valid) hc.continuousOn
  have hin : P.inside x := fun i => ⟨hx.1 i,hx.2 i⟩
  have h (a) : f x ≤ U.u a x := by unfold f;rw [Finset.inf'_apply];exact inf'_le _ (mem_univ a)
  refine ⟨x,f x,hin,h,?_⟩
  by_contra! bad
  obtain ⟨d,hd,hg⟩ := ascent P _ (convex_convexHull ℝ (U.g '' {a | U.u a x = f x}))
    (Set.toFinite _).isCompact_convexHull (Set.disjoint_left.mpr fun _ hn hz => bad _ hn hz)
  obtain ⟨y,hy,ht⟩ := improvement P U hin hd h (fun i hi => hg _ (subset_convexHull ℝ _ ⟨i,hi,rfl⟩))
  have hle : f y ≤ f x := hm (a := y) ⟨fun i => (hy i).1,fun i => (hy i).2⟩
  apply hle.not_gt
  change f x < (univ.inf' univ_nonempty U.u) y
  rw [Finset.inf'_apply,lt_inf'_iff]
  exact fun i _ => ht i


omit [Fintype I] in
theorem normal_identity {x z : I → ℝ} (hx : P.inside x) (hz : z ∈ normals P x) (i : I) :
    P.hi i * max (z i) 0 - P.lo i * max (-z i) 0 = z i * x i := by
  rcases lt_trichotomy (z i) 0 with h|h|h
  · have he := le_antisymm (le_of_not_gt fun e => h.not_ge ((hz i).1 e)) (hx i).1
    rw [max_eq_right h.le,max_eq_left (neg_nonneg.mpr h.le),he];ring
  · simp [h]
  · have he := le_antisymm (hx i).2 (le_of_not_gt fun e => h.not_ge ((hz i).2 e))
    rw [max_eq_left h.le,max_eq_right (neg_nonpos.mpr h.le),he];ring

theorem strong_duality [Nonempty A] (valid : ∀ i, P.lo i ≤ P.hi i) :
    Nonempty (LP P U) := by
  obtain ⟨x,s,hx,hr,z,hz,hh⟩ := optimal P U valid
  obtain ⟨μ,hμ,active⟩ := Law.of_hull _ _ hh
  obtain ⟨ν,hb,sub,eq,_⟩ := μ.sparsify U.g (fun _ => 0)
  have grad (i) : ν.avg (fun a => U.g a i) = z i := (eq i).trans (hμ i)
  refine ⟨⟨x,s,hx,hr,ν,fun i => max (z i) 0,fun i => max (-z i) 0,
    fun _ => le_max_right _ _,fun _ => le_max_right _ _,?_,?_,hb⟩⟩
  · intro i
    rw [grad]
    dsimp only
    rcases le_total 0 (z i) with h|h
    · rw [max_eq_left h,max_eq_right (neg_nonpos.mpr h),sub_zero]
    · rw [max_eq_right h,max_eq_left (neg_nonneg.mpr h)];ring
  · have he : ν.avg (fun a => U.u a x) = s := by
      exact (ν.congr_pos (g := fun _ => s) (fun a ha => active a
        (mem_filter.mp (sub (mem_filter.mpr ⟨mem_univ a,ha⟩))).2)).trans (ν.const s)
    simpa only [Rows.u,Law.add,Law.sum,Law.right,grad,normal_identity P hx hz] using he

theorem exact_lp : ExactLP := by
  intro I _ _ P valid _ n hn U
  letI : NeZero n := ⟨hn.ne'⟩
  exact strong_duality P U valid

end FixedPoint.EAH
