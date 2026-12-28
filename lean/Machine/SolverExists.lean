import Duality.FarkasBasic
import RationalLP.Faces
import FixedPoint.RationalOptimum

/-! The exact rational LP oracle `PolyOracle.LP.Solver` is inhabited, so `FixedPoint.Binary.signedLP`
and `FixedPoint.Binary.finiteLP`, which quantify over it, are not vacuous. Both dual certificates
come from `equalityFarkas` (vendored in `Duality/` from Dvorak and Kolmogorov, `madvorak/duality`);
the rational minimizer comes from `FixedPoint.RatGame.rational_optimum`. -/

noncomputable section
open Finset Matrix Classical

namespace PolyOracle.LP

variable {I J : Type} [Fintype I] [Fintype J] (c : I → ℚ) (V : I → J → ℚ) (s : Finset I)

/-- Infeasible face: a common direction offsets every allowed cost. -/
theorem separate_of_infeasible (h : ∀ μ : Law I, ¬ eligible V s μ) :
    ∃ x : J → ℝ, ∀ i ∈ s, 0 ≤ eval c V x i := by
  let A : Matrix (Option J) I ℝ := fun r i =>
    if i ∈ s then (match r with | some j => (V i j : ℝ) | none => 1) else 0
  let b : Option J → ℝ := fun r => match r with | some _ => 0 | none => 1
  have no : ¬ ∃ u : I → ℝ, 0 ≤ u ∧ A *ᵥ u = b := by
    rintro ⟨u, hu, hA⟩
    let w : I → ℝ := fun i => if i ∈ s then u i else 0
    have row (r : Option J) : ∑ i, w i * (match r with | some j => (V i j : ℝ) | none => 1) = b r := by
      rw [← congrFun hA r]
      simp only [Matrix.mulVec, dotProduct]
      refine sum_congr rfl fun i _ => ?_
      by_cases hi : i ∈ s <;> simp [A, w, hi, mul_comm]
    refine h ⟨w, fun i => ?_, by simpa [b] using row none⟩ ⟨fun j => ?_, fun i hi => ?_⟩
    · by_cases hi : i ∈ s
      · simp only [w, hi, if_true]; exact hu i
      · simp [w, hi]
    · simpa [Law.avg, b] using row (some j)
    · by_contra hs
      simp [w, hs] at hi
  obtain ⟨y, hy, hb⟩ := (or_of_neq (equalityFarkas A b)).resolve_left no
  have ht : y none < 0 := by simpa [b, dotProduct, Fintype.sum_option] using hb
  let K := ∑ i, |(c i : ℝ)|
  have hl : 0 ≤ K / (-y none) := div_nonneg (sum_nonneg fun _ _ => abs_nonneg _) (by linarith)
  refine ⟨fun j => K / (-y none) * y (some j), fun i hi => ?_⟩
  have col := hy i
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_option, Matrix.transpose_apply, A, hi,
    if_true, Pi.zero_apply] at col
  have hK : |(c i : ℝ)| ≤ K := single_le_sum (f := fun k => |(c k : ℝ)|) (fun _ _ => abs_nonneg _) (mem_univ i)
  have e : ∑ j, (V i j : ℝ) * (K / (-y none) * y (some j)) = K / (-y none) * ∑ j, (V i j : ℝ) * y (some j) := by
    rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring
  have m : K / (-y none) * (-y none) ≤ K / (-y none) * ∑ j, (V i j : ℝ) * y (some j) :=
    mul_le_mul_of_nonneg_left (by linarith [col]) hl
  rw [div_mul_cancel₀ _ (by linarith : (-y none) ≠ 0)] at m
  unfold eval
  rw [e]
  linarith [neg_abs_le (c i : ℝ)]

/-- Strong duality at the optimal value, by Farkas with one slack column. -/
theorem dual_of_optimal (β : ℝ) (hβ : ∀ μ : Law I, eligible V s μ → β ≤ price c μ) :
    ∃ x : J → ℝ, ∀ i ∈ s, β ≤ eval c V x i := by
  let A : Matrix (Option J) (Option I) ℝ := fun r k => match r, k with
    | some j, some i => if i ∈ s then (V i j : ℝ) else 0
    | none, some i => if i ∈ s then β - c i else 0
    | some _, none => 0
    | none, none => -1
  let b : Option J → ℝ := fun r => match r with | some _ => 0 | none => 1
  have no : ¬ ∃ u : Option I → ℝ, 0 ≤ u ∧ A *ᵥ u = b := by
    rintro ⟨u, hu, hA⟩
    have hun : 0 ≤ u none := hu none
    let w : I → ℝ := fun i => if i ∈ s then u (some i) else 0
    have w0 (i : I) : 0 ≤ w i := by
      by_cases hi : i ∈ s
      · simp only [w, hi, if_true]; exact hu (some i)
      · simp [w, hi]
    have rowj (j : J) : ∑ i, w i * (V i j : ℝ) = 0 := by
      have := congrFun hA (some j)
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_option, A, b, zero_mul, zero_add] at this
      rw [← this]
      refine sum_congr rfl fun i _ => ?_
      by_cases hi : i ∈ s <;> simp [w, hi, mul_comm]
    have row0 : ∑ i, w i * (β - c i) = 1 + u none := by
      have := congrFun hA none
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_option, A, b] at this
      have e : ∑ i, w i * (β - c i) = ∑ i, (if i ∈ s then β - c i else 0) * u (some i) :=
        sum_congr rfl fun i _ => by by_cases hi : i ∈ s <;> simp [w, hi, mul_comm]
      rw [e]; linarith
    have hS : 0 < ∑ i, w i := by
      by_contra hle
      push_neg at hle
      have hz (i : I) : w i = 0 :=
        le_antisymm (le_trans (single_le_sum (fun k _ => w0 k) (mem_univ i)) hle) (w0 i)
      have : ∑ i, w i * (β - c i) = 0 := by simp [hz]
      linarith [hun]
    let μ : Law I := ⟨fun i => w i / ∑ k, w k, fun i => div_nonneg (w0 i) hS.le,
      by rw [← sum_div]; exact div_self hS.ne'⟩
    have elig : eligible V s μ := by
      refine ⟨fun j => ?_, fun i hi => ?_⟩
      · simp only [Law.avg, μ, div_mul_eq_mul_div, ← sum_div, rowj j, zero_div]
      · by_contra hs
        simp [μ, w, hs] at hi
    have hp := hβ μ elig
    have hc : ∑ i, w i * (c i : ℝ) = β * ∑ i, w i - (1 + u none) := by
      have e : ∑ i, w i * (β - c i) = β * ∑ i, w i - ∑ i, w i * (c i : ℝ) := by
        rw [mul_sum, ← sum_sub_distrib]; exact sum_congr rfl fun _ _ => by ring
      linarith
    have pr : price c μ = (∑ i, w i * (c i : ℝ)) / ∑ i, w i := by
      simp only [price, Law.avg, μ, div_mul_eq_mul_div, ← sum_div]
    rw [pr, hc, le_div_iff₀ hS] at hp
    linarith [hun]
  obtain ⟨y, hy, hb⟩ := (or_of_neq (equalityFarkas A b)).resolve_left no
  have ht : y none < 0 := by simpa [b, dotProduct, Fintype.sum_option] using hb
  refine ⟨fun j => y (some j) / (-y none), fun i hi => ?_⟩
  have col := hy (some i)
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_option, Matrix.transpose_apply, A, hi,
    if_true, Pi.zero_apply] at col
  have e : ∑ j, (V i j : ℝ) * (y (some j) / -y none) = (∑ j, (V i j : ℝ) * y (some j)) / -y none := by
    rw [sum_div]; exact sum_congr rfl fun _ _ => by ring
  unfold eval
  rw [e, ← sub_le_iff_le_add', le_div_iff₀ (by linarith)]
  nlinarith

section optimum
open FixedPoint

/-- The face LP in the row format of `FixedPoint.Arrays`. -/
def faceRows : I ⊕ Option J → Arrays.Constraint I
  | .inl i => if i ∈ s then ⟨fun k => if k = i then -1 else 0, false, 0⟩
      else ⟨fun k => if k = i then 1 else 0, true, 0⟩
  | .inr none => ⟨fun _ => 1, true, 1⟩
  | .inr (some j) => ⟨fun i => (V i j : ℝ), true, 0⟩

omit [Fintype J] in
theorem face_feasible {x : I → ℝ} (h : Arrays.feasible (faceRows V s) x) :
    (∀ i, 0 ≤ x i) ∧ (∀ i, i ∉ s → x i = 0) ∧ ∑ i, x i = 1 ∧
      ∀ j, ∑ i, x i * (V i j : ℝ) = 0 := by
  refine ⟨fun i => ?_, fun i hi => ?_, ?_, fun j => ?_⟩
  · have := h (.inl i)
    by_cases hi : i ∈ s
    · simp [faceRows, hi, Arrays.Constraint.holds, Arrays.dot] at this; linarith
    · simp [faceRows, hi, Arrays.Constraint.holds, Arrays.dot] at this; linarith
  · simpa [faceRows, hi, Arrays.Constraint.holds, Arrays.dot] using h (.inl i)
  · simpa [faceRows, Arrays.Constraint.holds, Arrays.dot] using h (.inr none)
  · simpa [faceRows, Arrays.Constraint.holds, Arrays.dot] using h (.inr (some j))

omit [Fintype J] in
theorem law_feasible {μ : Law I} (h : eligible V s μ) : Arrays.feasible (faceRows V s) μ.w := by
  rintro (i | _ | j)
  · by_cases hi : i ∈ s
    · simp [faceRows, hi, Arrays.Constraint.holds, Arrays.dot, μ.pos i]
    · have : μ.w i = 0 := le_antisymm (not_lt.mp fun p => hi (h.2 i p)) (μ.pos i)
      simp [faceRows, hi, Arrays.Constraint.holds, Arrays.dot, this]
  · simpa [faceRows, Arrays.Constraint.holds, Arrays.dot] using μ.total
  · simpa [faceRows, Arrays.Constraint.holds, Arrays.dot, Law.avg] using h.1 j

omit [Fintype I] [Fintype J] in
theorem face_rational : RatGame.RationalMatrix (faceRows V s) := by
  rintro (i | _ | j)
  · by_cases hi : i ∈ s
    · refine ⟨by simp [faceRows, hi], fun k => ?_⟩
      simp only [faceRows, hi, if_true]
      split_ifs
      · exact neg_mem (one_mem _)
      · exact zero_mem _
    · refine ⟨by simp [faceRows, hi], fun k => ?_⟩
      simp only [faceRows, hi, if_false]
      split_ifs
      · exact one_mem _
      · exact zero_mem _
  · exact ⟨one_mem _, fun _ => one_mem _⟩
  · refine ⟨zero_mem _, fun i => ?_⟩
    simp only [faceRows]
    exact RingHom.mem_fieldRange.mpr ⟨V i j, by simp⟩

omit [Fintype J] in
theorem face_optimal (h : ∃ μ : Law I, eligible V s μ) :
    ∃ x, Arrays.optimal (faceRows V s) (fun i => (c i : ℝ)) x := by
  obtain ⟨μ, hμ⟩ := h
  let S := {x : I → ℝ | Arrays.feasible (faceRows V s) x}
  have cont (v : I → ℝ) : Continuous fun x : I → ℝ => Arrays.dot x v :=
    continuous_finset_sum _ fun i _ => (continuous_apply i).mul continuous_const
  have closed : IsClosed S := by
    have e : S = ⋂ r, {x | (faceRows V s r).holds x} := by ext; simp [S, Arrays.feasible]
    rw [e]
    refine isClosed_iInter fun r => ?_
    by_cases q : (faceRows V s r).equality = true
    · simp only [Arrays.Constraint.holds, q, if_true]
      exact isClosed_eq (cont _) continuous_const
    · simp only [Arrays.Constraint.holds, q]
      exact isClosed_le (cont _) continuous_const
  have sub : S ⊆ Set.Icc 0 1 := by
    intro x hx
    obtain ⟨p, -, one, -⟩ := face_feasible V s hx
    exact ⟨fun i => p i, fun i => by
      simpa [one] using single_le_sum (f := x) (fun k _ => p k) (mem_univ i)⟩
  obtain ⟨x, hx, hmin⟩ := (isCompact_Icc.of_isClosed_subset closed sub).exists_isMinOn
    ⟨μ.w, law_feasible V s hμ⟩ (cont _).continuousOn
  exact ⟨x, hx, fun y hy => isMinOn_iff.mp hmin y hy⟩

theorem face_minimum (h : ∃ μ : Law I, eligible V s μ) : Nonempty (Minimum c V s) := by
  obtain ⟨y, ⟨feas, best⟩, hq⟩ :=
    RatGame.rational_optimum (faceRows V s) (fun i => (c i : ℝ)) (face_optimal c V s h)
      (face_rational V s)
  obtain ⟨p, z, one, bal⟩ := face_feasible V s feas
  have hq' (i : I) : ∃ q : ℚ, (q : ℝ) = y i := by
    obtain ⟨q, e⟩ := RingHom.mem_fieldRange.mp (hq i)
    exact ⟨q, by simpa using e⟩
  choose w hw using hq'
  let law : Law I := ⟨y, p, one⟩
  have ok : eligible V s law :=
    ⟨fun j => by simpa [Law.avg, law] using bal j, fun i hi => by
      by_contra hs
      have := z i hs
      simp [law, this] at hi⟩
  have val : price c law = ((∑ i, w i * c i : ℚ) : ℝ) := by
    simp [price, Law.avg, law, hw]
  have best' (μ : Law I) (hμ : eligible V s μ) : ((∑ i, w i * c i : ℚ) : ℝ) ≤ price c μ := by
    have := best μ.w (law_feasible V s hμ)
    rw [← val]
    simpa [price, Law.avg, law, Arrays.dot] using this
  obtain ⟨x, hx⟩ := dual_of_optimal c V s _ best'
  exact ⟨⟨∑ i, w i * c i, w, law, hw, ok, val, best', x, hx⟩⟩

end optimum

/-- An exact rational LP oracle: the optimum with a dual certificate, or infeasibility with a
separating direction. -/
def exactSolver : Solver := fun I _ _ _ c V s =>
  if h : ∃ μ : Law I, eligible V s μ then .opt (face_minimum c V s h).some
  else .empty (fun μ hμ => h ⟨μ, hμ⟩) (separate_of_infeasible c V s fun μ hμ => h ⟨μ, hμ⟩)

theorem solver_nonempty : Nonempty Solver := ⟨exactSolver⟩

end PolyOracle.LP

