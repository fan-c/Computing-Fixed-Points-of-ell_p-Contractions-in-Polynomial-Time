import FixedPoint.Conditioning
import Mathlib.Analysis.NormedSpace.HahnBanach.Separation
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.Convex.Topology

/-! Finite probability, separation and support reduction. A single
elimination routine serves both the LP dual and the signed walk. -/
noncomputable section
open Finset
namespace FixedPoint
namespace Law

variable {A B J : Type} [Fintype A] [Fintype B] [Fintype J]

omit [Fintype J] in
theorem push (μ : Law A) (f : A → B) :
    ∃ ν : Law B, (∀ g, ν.avg g = μ.avg (fun i => g (f i))) ∧
      ∀ j, 0 < ν.w j → ∃ i, f i = j := by
  classical
  let ν : Law B := ⟨fun j => ∑ i, if f i = j then μ.w i else 0,
    fun _ => sum_nonneg fun _ _ => by split <;> simp [μ.pos],
    by rw [sum_comm];simp [μ.total]⟩
  refine ⟨ν,?_,?_⟩
  · intro g
    simp only [avg,ν,sum_mul,ite_mul,zero_mul]
    rw [sum_comm];simp
  · intro j hj
    by_contra! h
    simp [ν,h] at hj

omit [Fintype J] in
theorem of_hull (v : A → J → ℝ) (s : Set A) {x : J → ℝ}
    (hx : x ∈ convexHull ℝ (v '' s)) :
    ∃ μ : Law A, (∀ j, μ.avg (fun i => v i j) = x j) ∧ ∀ i, 0 < μ.w i → i ∈ s := by
  obtain ⟨ι,_,z,w,hz,_,hp,ht,he⟩ := eq_pos_convex_span_of_mem_convexHull hx
  choose f hf hf' using fun i => hz (Set.mem_range_self i)
  let ν : Law ι := ⟨w,fun i => (hp i).le,ht⟩
  obtain ⟨μ,hm,hs⟩ := ν.push f
  refine ⟨μ, fun j => ?_,fun i hi => ?_⟩
  · rw [hm]
    simpa [avg,ν,hf',sum_apply] using congrFun he j
  · obtain ⟨k,rfl⟩ := hs i hi
    exact hf k

theorem functional (l : (J → ℝ) →L[ℝ] ℝ) :
    ∃ v : J → ℝ, ∀ x, l x = ∑ j, x j * v j := by
  classical
  let e := fun i j : J => if i = j then (1:ℝ) else 0
  refine ⟨fun j => l (e j), fun x => ?_⟩
  have h : (∑ j, x j • e j) = x := by
    funext j
    simp [e,sum_apply]
  calc l x = l (∑ j, x j • e j) := congrArg l h.symm
       _ = _ := by simp

theorem feasible (v : A → J → ℝ)
    (ger : ∀ u : J → ℝ, ∃ a, ∑ j, v a j * u j ≤ 0) :
    ∃ μ : Law A, ∀ j, μ.avg (fun a => v a j) = 0 := by
  have hx : (0 : J → ℝ) ∈ convexHull ℝ (v '' Set.univ) := by
    by_contra h
    obtain ⟨l,b,hb,hl⟩ := geometric_hahn_banach_point_closed (convex_convexHull ℝ _)
      (Set.finite_univ.image v).isCompact_convexHull.isClosed h
    obtain ⟨u,hu⟩ := functional l
    obtain ⟨a,ha⟩ := ger u
    have h' := hl _ (subset_convexHull ℝ _ ⟨a,Set.mem_univ _,rfl⟩)
    rw [map_zero] at hb
    rw [hu] at h'
    linarith
  obtain ⟨μ,h,_⟩ := of_hull v _ hx
  exact ⟨μ,h⟩

def Basic (μ : Law A) (v : A → J → ℝ) :=
  LinearIndependent ℝ (fun i : μ.Support => ((1:ℝ),v i.val))

theorem Basic.card {μ : Law A} {v : A → J → ℝ} (h : μ.Basic v) :
    Fintype.card μ.Support ≤ Fintype.card J + 1 := by
  simpa [Module.finrank_prod,Module.finrank_pi,Nat.add_comm] using
    (show LinearIndependent ℝ _ from h).fintype_card_le_finrank

omit [Fintype J] in
theorem direction (μ : Law A) (v : A → J → ℝ) (pen : A → ℝ) (h : ¬μ.Basic v) :
    ∃ c : A → ℝ, (∀ i, μ.w i = 0 → c i = 0) ∧ (∑ i, c i) = 0 ∧
      (∀ j, ∑ i, c i * v i j = 0) ∧ (∑ i, c i * pen i) ≤ 0 ∧ ∃ i, c i < 0 := by
  classical
  rw [Basic,Fintype.linearIndependent_iff] at h
  push_neg at h
  obtain ⟨k,hk,a,ha⟩ := h
  let c := fun i => if hi : 0 < μ.w i then k ⟨i,hi⟩ else 0
  have hz (i) (hi : μ.w i = 0) : c i = 0 := by simp [c,hi]
  have eq (u : A → ℝ) : ∑ i, c i * u i = ∑ i : μ.Support, k i * u i.val := by
    rw [← Fintype.sum_subtype_add_sum_subtype (fun i => 0 < μ.w i)]
    have ht : ∀ i : {i // ¬0 < μ.w i}, c i = 0 := fun i =>
      hz _ (le_antisymm (le_of_not_gt i.property) (μ.pos i))
    simp only [ht,zero_mul,sum_const_zero,add_zero]
    exact sum_congr rfl (fun i _ => by simp [c,i.property])
  have h₀ : ∑ i, c i = 0 := by
    have h₁ := congrArg Prod.fst hk
    simpa [Prod.fst_sum] using (show (∑ i, c i * 1) = 0 from
      (eq (fun _ => 1)).trans (by simpa [Prod.fst_sum] using h₁))
  have h₁ (j) : ∑ i, c i * v i j = 0 := by
    rw [eq (fun i => v i j)]
    simpa [Prod.snd_sum,sum_apply] using congrArg (fun x : ℝ × (J → ℝ) => x.2 j) hk
  have ha' : c a ≠ 0 := by simpa [c,a.property] using ha
  have neg : ∃ i, c i < 0 := by
    by_contra! hn
    exact ha' ((sum_eq_zero_iff_of_nonneg (fun i _ => hn i)).mp h₀ a (mem_univ _))
  have pos : ∃ i, 0 < c i := by
    by_contra! hn
    exact ha' ((sum_eq_zero_iff_of_nonpos (fun i _ => hn i)).mp h₀ a (mem_univ _))
  rcases le_total (∑ i, c i * pen i) 0 with h|h
  · exact ⟨c,hz,h₀,h₁,h,neg⟩
  obtain ⟨i,hi⟩ := pos
  exact ⟨fun i => -c i,fun j hj => by simp [hz j hj],by simp [h₀],
    fun j => by simp [neg_mul,h₁],by simpa [neg_mul] using h, i, neg_lt_zero.mpr hi⟩


def supp (μ : Law A) := univ.filter (fun i => 0 < μ.w i)

omit [Fintype J] in
theorem eliminate (μ : Law A) (v : A → J → ℝ) (pen : A → ℝ) (h : ¬μ.Basic v) :
    ∃ ν : Law A, ν.supp ⊂ μ.supp ∧
      (∀ j, ν.avg (fun i => v i j) = μ.avg (fun i => v i j)) ∧ ν.avg pen ≤ μ.avg pen := by
  classical
  obtain ⟨c,hz,hc,hv,hp,i,hi⟩ := μ.direction v pen h
  let s := univ.filter (fun i => c i < 0)
  obtain ⟨a,ha,hm⟩ := exists_min_image s (fun i => μ.w i / -c i)
    ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  have hn : 0 < -c a := neg_pos.mpr (mem_filter.mp ha).2
  let t := μ.w a / -c a
  have ht : 0 ≤ t := div_nonneg (μ.pos _) hn.le
  have hw (j) : 0 ≤ μ.w j + t*c j := by
    rcases lt_or_ge (c j) 0 with hj|hj
    · have h' := (le_div_iff₀ (neg_pos.mpr hj)).mp (hm j (mem_filter.mpr ⟨mem_univ _,hj⟩))
      dsimp [t]; linarith
    · exact add_nonneg (μ.pos _) (mul_nonneg ht hj)
  let ν : Law A := ⟨fun j => μ.w j + t*c j,hw,
    by rw [sum_add_distrib,← mul_sum,hc,μ.total];ring⟩
  have eq (u : A → ℝ) : ν.avg u = μ.avg u + t*∑ i,c i*u i := by
    simp only [ν,avg,add_mul,mul_assoc,sum_add_distrib,mul_sum]
  refine ⟨ν,⟨?_,?_⟩,fun j => by rw [eq,hv,mul_zero,add_zero],?_⟩
  · intro j hj
    have hy := (mem_filter.mp hj).2
    apply mem_filter.mpr
    refine ⟨mem_univ _,lt_of_le_of_ne (μ.pos j) ?_⟩
    intro h'
    simp [ν,h'.symm,hz j h'.symm] at hy
  · intro hs
    have hp' : 0 < μ.w a := lt_of_le_of_ne (μ.pos a) (fun e => hn.ne (by simp [hz a e.symm]))
    have hν : 0 < μ.w a + t*c a := (mem_filter.mp (hs (mem_filter.mpr ⟨mem_univ a,hp'⟩))).2
    have hh : t*(-c a) = μ.w a := div_mul_cancel₀ _ hn.ne'
    linarith
  · rw [eq]
    exact add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos ht hp)

omit [Fintype J] in
theorem sparsify (μ : Law A) (v : A → J → ℝ) (pen : A → ℝ) :
    ∃ ν : Law A, ν.Basic v ∧ ν.supp ⊆ μ.supp ∧
      (∀ j, ν.avg (fun i => v i j) = μ.avg (fun i => v i j)) ∧ ν.avg pen ≤ μ.avg pen := by
  classical
  by_cases h : μ.Basic v
  · exact ⟨μ,h,Subset.rfl,fun _ => rfl,le_rfl⟩
  obtain ⟨ν,hs,hv,hp⟩ := μ.eliminate v pen h
  obtain ⟨σ,hb,hsub,he,hc⟩ := ν.sparsify v pen
  exact ⟨σ,hb,Subset.trans hsub hs.1,fun j => (he j).trans (hv j),hc.trans hp⟩
termination_by μ.supp.card
decreasing_by exact card_lt_card hs

end Law
end FixedPoint
