import FixedPoint.OpService

noncomputable section
open Finset
namespace FixedPoint.Tariff.Signed

open One.Paper Arrays Simplex Scalar
variable {I J : Type} [Fintype I] [Fintype J]

/-- Expand all coordinate minimizations against the current positive
support. At each step the support mask and unit objective are rebuilt. -/
def expandSweep (L : Solver) (D : Simplex.Data I J) :
    List I → {μ // D.valid μ} → Scalar {μ // D.valid μ}
  | [], μ => reg μ
  | i::is, μ =>
    let ν := reduceAt L D i μ
    let z := expandSweep L D is ⟨ν.val,ν.property.1.1⟩
    ⟨z.val,prep μ.val i + (Assembly.assemble (Assembly.laws D μ.val.supp)
      (Simplex.indicator i)).ops + z.ops⟩

theorem sweepCost (L : Solver) (D : Simplex.Data I J) (is : List I) (μ : {μ // D.valid μ}) :
    (expandSweep L D is μ).val = sweep L D is μ ∧
    (expandSweep L D is μ).ops ≤ is.length *
      Cost.matrix (Fintype.card I) (Simplex.rows (Fintype.card I) (Fintype.card J)) := by
  induction is generalizing μ with
  | nil => simp [expandSweep,reg,sweep]
  | cons i is ih =>
    let ν := reduceAt L D i μ
    have g := ih ⟨ν.val,ν.property.1.1⟩
    rw [expandSweep,sweep,List.length_cons,Nat.succ_mul,add_comm (_ * _)]
    exact ⟨g.1,Nat.add_le_add (reduce_arrays D μ.val i) g.2⟩

/-- The ordinary adapter for an arbitrary signed LP. The dot product
establishing the objective cutoff is evaluated from the first solution. -/
def expanded (L : Solver) (v : I → J → ℝ) (c : I → ℝ)
    (h : ∃ μ : Law I, ∀ j, μ.avg (fun i => v i j) = 0) : Scalar (Law I) := by
  let D : Simplex.Data I J := ⟨v,fun _ => 0,fun _ => 0,0⟩
  have f (μ : Law I) (e : ∀ j, μ.avg (fun i => v i j) = 0) : D.feasible univ μ :=
    ⟨⟨e,(μ.const 0).le⟩,subset_univ _⟩
  let μ := L.solve D univ c (by obtain ⟨μ,e⟩ := h;exact ⟨μ,f _ e⟩)
  let val := Scalar.sum univ fun i => (reg (μ.val.w i)).mul (reg (c i))
  let E : Simplex.Data I J := ⟨v,fun _ => 0,c,val.val⟩
  let x : {σ // E.valid σ} := ⟨μ.val,μ.property.1.1.1,le_rfl⟩
  let y := expandSweep L E univ.toList x
  exact ⟨y.val.val,(Assembly.assemble (Assembly.laws D univ) c).ops + val.ops + y.ops⟩

theorem invoice_spec (L : Solver) (v : I → J → ℝ) (c : I → ℝ)
    (h : ∃ μ : Law I, ∀ j, μ.avg (fun i => v i j) = 0) :
    (expanded L v c h).val = ((fromSolver L).solve v c h).val ∧
    (expanded L v c h).ops ≤ invoice (Fintype.card I) (Fintype.card J) := by
  unfold expanded
  dsimp only
  refine ⟨?_,?_⟩
  · rw [(sweepCost _ _ _ _).1];rfl
  · apply le_trans (Nat.add_le_add
        (Nat.add_le_add_right (Assembly.law_assembly _ _ _).2 _) (sweepCost _ _ _ _).2)
    simp only [invoice,Scalar.sum,reg,Scalar.mul,Finset.length_toList,
        card_univ,sum_const,smul_eq_mul,zero_add,Nat.succ_mul]
    omega

end FixedPoint.Tariff.Signed
