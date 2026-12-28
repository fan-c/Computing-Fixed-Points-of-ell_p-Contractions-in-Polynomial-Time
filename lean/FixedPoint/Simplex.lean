import FixedPoint.Sparsify

/-! Ordinary exact LP calls suffice to obtain a basic law. The solver is
allowed to return dense optima. Every program below has nonnegative weights
of sum one, a vector of balance equations, one cap, and some forbidden
indices. All calls have a feasible witness in Prop. -/
noncomputable section
open Finset
namespace FixedPoint.Simplex

structure Data (A J : Type) where
  v : A → J → ℝ
  rhs : J → ℝ
  penalty : A → ℝ
  cap : ℝ

variable {A J : Type} [Fintype A] [Fintype J]

def Data.valid (D : Data A J) (μ : Law A) :=
  (∀ j, μ.avg (fun i => D.v i j) = D.rhs j) ∧ μ.avg D.penalty ≤ D.cap

def Data.feasible (D : Data A J) (S : Finset A) (μ : Law A) :=
  D.valid μ ∧ μ.supp ⊆ S

def Data.optimal (D : Data A J) (S : Finset A) (c : A → ℝ) (μ : Law A) :=
  D.feasible S μ ∧ ∀ ν, D.feasible S ν → μ.avg c ≤ ν.avg c

/-- A fixed choice of *ordinary* LP optimum. The equations, allowed
indices and scalar objective are the entire input to the oracle. -/
structure Solver where
  solve : ∀ {A J : Type} [Fintype A] [Fintype J] (D : Data A J)
    (S : Finset A) (c : A → ℝ), (∃ μ, D.feasible S μ) → {μ // D.optimal S c μ}

def rows (m d : ℕ) := 2*m + d + 2

omit [Fintype J] in
/-- Mathematical consistency of the oracle contract, by compactness. -/
theorem attainable (D : Data A J) (S : Finset A) (c : A → ℝ) (h : ∃ μ, D.feasible S μ) :
    ∃ μ, D.optimal S c μ := by
  classical
  let K : Set (A → ℝ) := Set.Icc 0 1 ∩
    ({x | ∑ i, x i = 1} ∩
    ((⋂ j, {x | ∑ i, x i * D.v i j = D.rhs j}) ∩
    ({x | ∑ i, x i * D.penalty i ≤ D.cap} ∩
      (⋂ i : {a // a ∉ S}, {x | x i.val = 0}))))
  have closed : IsCompact K := by
    apply isCompact_Icc.inter_right
    refine (isClosed_eq ?_ continuous_const).inter ((isClosed_iInter fun j =>
      isClosed_eq ?_ continuous_const).inter ((isClosed_le ?_ continuous_const).inter
      (isClosed_iInter fun i => isClosed_eq ?_ continuous_const))) <;> fun_prop
  have mem (μ : Law A) (f : D.feasible S μ) : μ.w ∈ K := by
    refine ⟨⟨μ.pos,fun i => ?_⟩,μ.total,Set.mem_iInter.mpr f.1.1,
      f.1.2,Set.mem_iInter.mpr ?_⟩
    · exact (single_le_sum (f := μ.w) (fun j _ => μ.pos j) (mem_univ i)).trans_eq μ.total
    · intro i
      exact le_antisymm (le_of_not_gt (fun hi => i.property
        (f.2 (mem_filter.mpr ⟨mem_univ _,hi⟩)))) (μ.pos _)
  obtain ⟨μ,hμ⟩ := h
  obtain ⟨x,hx,minimal⟩ := closed.exists_isMinOn ⟨_,mem μ hμ⟩
    (show ContinuousOn (fun x : A → ℝ => ∑ i, x i*c i) K by fun_prop)
  let ν : Law A := ⟨x,hx.1.1,hx.2.1⟩
  refine ⟨ν,⟨⟨Set.mem_iInter.mp hx.2.2.1,hx.2.2.2.1⟩,?_⟩,fun σ f => minimal (mem σ f)⟩
  intro i hi
  by_contra hn
  have hz : x i = 0 := Set.mem_iInter.mp hx.2.2.2.2 ⟨i,hn⟩
  exact (mem_filter.mp hi).2.ne hz.symm

def exactSolver : Solver where
  solve D S c h := ⟨(attainable D S c h).choose,(attainable D S c h).choose_spec⟩

variable (L : Solver) (D : Data A J)

def indicator (i : A) (j : A) : ℝ := by
  classical
  exact if j = i then 1 else 0

theorem indicator_avg (μ : Law A) (i : A) : μ.avg (indicator i) = μ.w i := by
  classical
  simp [Law.avg,indicator,mul_ite]

/-- Minimize one weight, with all previously removed weights fixed at zero.
Keep the support of the returned optimum. -/
def reduceAt (i : A) (μ : {μ // D.valid μ}) :=
  L.solve D μ.val.supp (indicator i) ⟨μ.val,μ.property,Subset.rfl⟩

def sweep : List A → {μ // D.valid μ} → {μ // D.valid μ}
  | [], μ => μ
  | i :: rest, μ =>
    let ν := reduceAt L D i μ
    sweep rest ⟨ν.val,ν.property.1.1⟩

theorem sweep_spec (is : List A) (μ : {μ // D.valid μ}) :
    let ν := (sweep L D is μ).val
    ν.supp ⊆ μ.val.supp ∧ ∀ σ, D.valid σ → σ.supp ⊆ ν.supp →
      ∀ i ∈ is, i ∈ ν.supp → i ∈ σ.supp := by
  induction is generalizing μ with
  | nil => exact ⟨Subset.rfl,by simp⟩
  | cons i is ih =>
    let z := reduceAt L D i μ
    let y : {μ // D.valid μ} := ⟨z.val,z.property.1.1⟩
    obtain ⟨hs,hmin⟩ := ih y
    have sub : (sweep L D (i :: is) μ).val.supp ⊆ μ.val.supp :=
      Subset.trans hs z.property.1.2
    refine ⟨sub,?_⟩
    intro σ hσ inc j hj pos
    rcases List.mem_cons.mp hj with rfl|tail
    · have le := z.property.2 σ ⟨hσ,Subset.trans inc sub⟩
      rw [indicator_avg,indicator_avg] at le
      exact mem_filter.mpr ⟨mem_univ _,lt_of_lt_of_le (mem_filter.mp (hs pos)).2 le⟩
    · exact hmin σ hσ inc j tail pos

def prune (μ : {μ // D.valid μ}) := sweep L D univ.toList μ

theorem prune_basic (μ : {μ // D.valid μ}) : (prune L D μ).val.Basic D.v := by
  let ν := (prune L D μ).val
  by_contra h
  obtain ⟨σ,hs,hv,hp⟩ := ν.eliminate D.v D.penalty h
  have f := (prune L D μ).property
  have ok : D.valid σ := ⟨fun j => (hv j).trans (f.1 j),hp.trans f.2⟩
  exact hs.2 (fun i hi => (sweep_spec L D univ.toList μ).2 σ ok hs.1 i (by simp) hi)

def sweepCalls (is : List A) : ℕ :=
  match is with
  | [] => 0
  | _ :: rest => sweepCalls rest + 1

omit [Fintype A] in
theorem calls_eq (is : List A) : sweepCalls is = is.length := by
  induction is with
  | nil => rfl
  | cons i is ih => rw [sweepCalls,ih,List.length_cons]

theorem prune_calls (A : Type) [Fintype A] :
    sweepCalls (univ : Finset A).toList = Fintype.card A := by
  rw [calls_eq,length_toList,card_univ]

end FixedPoint.Simplex
