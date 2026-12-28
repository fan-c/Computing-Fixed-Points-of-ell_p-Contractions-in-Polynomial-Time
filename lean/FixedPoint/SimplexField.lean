import FixedPoint.Pieces

/-! Simplex and coefficient arrays for a full cell. The game sees the
actual piece × coefficient indices, including the final mass. -/
noncomputable section
open Finset Real
namespace FixedPoint.Draft.Shape
variable {r ζ : ℝ} (s : Shape r ζ) (C : Span)

def deg (i : Option (Fin s.n)) := i.elim s.n Fin.val
def massAt (t : ℝ) (i : Option (Fin s.n)) := i.elim (t^s.n) (fun j => mass t j)
def θ (i : s.Tag) (x : ℝ) := (x-s.a C i)/s.width C i

theorem coordinate (i : s.Tag) (x : ℝ) (hx : s.a C i ≤ x ∧ x ≤ s.b C i) :
    s.θ C i x ∈ Set.Icc (0:ℝ) 1 ∧ x = s.a C i + s.width C i * s.θ C i x := by
  have hp : 0 < s.width C i := sub_pos.mpr (s.geometry C i).2.1
  refine ⟨⟨div_nonneg (sub_nonneg.mpr hx.1) hp.le,(div_le_one hp).mpr (by unfold width; linarith [hx.2])⟩,?_⟩
  rw [θ,mul_div_cancel₀ _ hp.ne'];ring

def vertex (x : ℝ) (hx : C.mem x) (i : s.Key) :=
  let j := (s.locate C x hx).val
  if i.1 = j then s.massAt (s.θ C j x) i.2 else 0

instance (v : ℝ) : Decidable (C.mem v) := by unfold Span.mem; infer_instance

def psi (v : ℝ) (i : s.Key) :=
  if C.mem v then 0 else
  partialSum (V r (v-s.a C i.1)) r (s.ratio C i.1 v) (s.deg i.2)

def dot {I : Type} [Fintype I] (w q : I → ℝ) := ∑ i, w i * q i

theorem vertex_simplex (x : ℝ) (hx : C.mem x) :
    (∀ i, 0 ≤ s.vertex C x hx i) ∧ ∑ i, s.vertex C x hx i = 1 := by
  let j := (s.locate C x hx).val
  obtain ⟨p,q,t⟩ := simplex (s.coordinate C j x (s.locate C x hx).property).1 s.n
  constructor
  · rintro ⟨i,a⟩
    change 0 ≤ if i = j then s.massAt (s.θ C j x) a else 0
    split
    · cases a with
      | none => exact q
      | some k => exact p _
    · exact le_rfl
  · rw [Fintype.sum_prod_type]
    change ∑ i : s.Tag, ∑ a, (if i = j then s.massAt (s.θ C j x) a else 0) = 1
    simp only [← ite_sum_zero,Finset.sum_ite_eq',mem_univ,if_true,Fintype.sum_option]
    rw [add_comm]
    rwa [← Fin.sum_univ_eq_sum_range] at t

theorem vertex_eq (x : ℝ) (hx : C.mem x) {v : ℝ} (hv : ¬C.mem v) :
    let j := (s.locate C x hx).val
    dot (s.vertex C x hx) (s.psi C v) =
      read (s.θ C j x) s.n (partialSum (V r (v-s.a C j)) r (s.ratio C j v)) := by
  intro j
  rw [dot,Fintype.sum_prod_type]
  rw [sum_eq_single j]
  · simp only [vertex,show (s.locate C x hx).val = j from rfl,if_true,psi,if_neg hv,
      Fintype.sum_option,deg,massAt,Option.elim,read]
    rw [add_comm,← Fin.sum_univ_eq_sum_range]
  · intro i _ h
    simp [vertex,show (s.locate C x hx).val = j from rfl,h]
  · simp

theorem anchor (i : s.Tag) : C.mem (s.a C i) :=
  ⟨(s.geometry C i).1,(s.geometry C i).2.1.le.trans (s.geometry C i).2.2.1⟩

theorem psi_signed {v σ : ℝ} (hu : v ∈ Set.Icc (0:ℝ) 1) (hv : ¬C.mem v)
    (hs : ∀ x, C.mem x → σ*V r (v-x) = |V r (v-x)|) (i : s.Key) :
    |s.psi C v i| ≤ 2 ∧ |v-s.a C i.1|^r/2 ≤ σ*s.psi C v i := by
  have m := s.anchor C i.1
  have e := bounds (V_unit s.hr (dist_one hu (Span.unit m))) s.hr
    (s.off C hv i.1).2 (hs _ m) (s.deg i.2)
  simpa only [psi,if_neg hv,abs_V] using e

theorem psi_bound {v : ℝ} (hu : v ∈ Set.Icc (0:ℝ) 1) (i : s.Key) :
    |s.psi C v i| ≤ 2 := by
  by_cases h : C.mem v
  · norm_num [psi,h]
  rcases lt_or_ge v C.a with l|l
  · apply (s.psi_signed C (σ := -1) hu h _ i).1
    intro x hx
    rw [V,if_neg (by linarith [hx.1] : ¬0 ≤ v-x),abs_neg,abs_of_nonneg (Real.rpow_nonneg (abs_nonneg (v-x)) r)]
    ring
  · have u : C.b < v := lt_of_not_ge fun H => h ⟨l,H⟩
    apply (s.psi_signed C (σ := 1) hu h _ i).1
    intro x hx
    rw [V,if_pos (by linarith [hx.2] : 0 ≤ v-x),abs_of_nonneg (Real.rpow_nonneg (abs_nonneg (v-x)) r),one_mul]

theorem nearby {v x y : ℝ} (hu : v ∈ Set.Icc (0:ℝ) 1) (hv : ¬C.mem v)
    (hx : C.mem x) (hy : C.mem y) (d : |x-y| ≤ s.h) :
    |V r (v-x) - V r (v-y)| ≤ ζ/4 := by
  apply grid_error (dist_one hu (Span.unit hx)) (dist_one hu (Span.unit hy)) s.hr _ _ s.step
  · by_cases t : v < C.a
    · right;constructor <;> linarith [hx.1,hy.1]
    · have := lt_of_not_ge (fun u => hv ⟨le_of_not_gt t,u⟩)
      left;constructor <;> linarith [hx.2,hy.2]
  · rw [show v-x-(v-y) = y-x by ring,abs_sub_comm];exact d

theorem vertex_error (x : ℝ) (hx : C.mem x) {v : ℝ}
    (hu : v ∈ Set.Icc (0:ℝ) 1) (hv : ¬C.mem v) :
    |dot (s.vertex C x hx) (s.psi C v) - V r (v-x)| ≤ ζ/4 := by
  let j := (s.locate C x hx).val
  have h : s.a C j ≤ x ∧ x ≤ s.b C j := (s.locate C x hx).property
  rw [s.vertex_eq C x hx hv]
  by_cases e : j.2.val = 0
  · have hs := (s.geometry C j).2.2.2
    rw [if_pos e] at hs
    have u : s.ratio C j v = 0 := if_pos e
    rw [u,constant_block]
    apply s.nearby C hu hv (s.anchor C j) hx
    rw [abs_of_nonpos (sub_nonpos.mpr h.1)]
    linarith [h.2]
  · obtain ⟨t,w⟩ := s.coordinate C j x h
    obtain ⟨hp,hd⟩ := s.off C hv j
    have z : (v-s.a C j)*(1+s.ratio C j v*s.θ C j x) = v-x := by
      rw [ratio,if_neg e,mul_add,mul_one,← mul_assoc,mul_div_cancel₀ _ (abs_pos.mp hp)]
      linarith
    have ha := dist_one hu (Span.unit hx)
    have k := inner_error s.hr hd t (z.symm ▸ ha : |(v-s.a C j)*(1+s.ratio C j v*s.θ C j x)| ≤ 1) s.n
    rw [z,abs_sub_comm] at k
    exact k.trans s.tail

end FixedPoint.Draft.Shape
