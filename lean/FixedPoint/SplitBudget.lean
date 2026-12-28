import FixedPoint.Coverage

/-! Cost of all adaptive trees for one pass. Both scales are read from a
compressed profile. Only the proofs mention a common refining mesh. -/
noncomputable section
open Finset
namespace FixedPoint.Store
open Partition
variable {J : Type} [Fintype J] [Nonempty J] {P : Problem J} {b : State J} {n : ℕ}
  (a : Store P b n)

theorem tree_lengths (j : J) :
    (a.tree j P.K).val.n ≤ P.nc ∧ (a.tree j P.N).val.n < P.ne := by
  let m := fun i => (a.models i).median.val
  let xs := windows P.B P.H 0 1 ∪ univ.image m
  let g := reference b xs.toList
  have hm (i : J) : b.cdf i (m i) = 1/2 := (a.models i).median.property.2
  have ha (i : J) : g.t.separates i (m i) :=
    g.aligned i _ (Finset.mem_toList.mpr (mem_union_right _ (mem_image_of_mem _ (mem_univ _))))
  have hw (i : J) x (hx : x ∈ windows P.B P.H 0 1) : g.t.separates i x :=
    g.aligned i _ (Finset.mem_toList.mpr (mem_union_left _ hx))
  let p := a.make g.history hw m (fun i => g.history.median i (m i) (hm i) (ha i))
  exact ⟨p.val.short j,p.val.fit j⟩

/-- The array read by the game uses exactly these computed edges. -/
theorem plan_edges [DecidableEq J] (j : J) (e : Fin a.plan.r.ne) :
    a.plan.r.grid.v j e = (a.tree j P.N).val.edge (min e.val (a.tree j P.N).val.n) := rfl

omit [Nonempty J] in
theorem tree_ops (hn : n ≤ P.budget) (j : J) (R : ℝ) :
    (a.tree j R).ops ≤ (a.tree j R).val.n * (2*(24+2*(21*P.axes))) :=
  Split.root_ops _ _ _ _ _ (a.cdf_slot hn j) _

theorem split_bound (hn : n ≤ P.budget) : a.splitOps ≤ 132*P.axes^3 := by
  have per (j : J) : (a.tree j P.K).ops + (a.tree j P.N).ops ≤ P.axes * (132*P.axes) := by
    refine (Nat.add_le_add (a.tree_ops hn j P.K) (a.tree_ops hn j P.N)).trans ?_
    rw [← Nat.add_mul]
    apply Nat.mul_le_mul
    · obtain ⟨c,f⟩ := a.tree_lengths j
      have : P.nc + P.ne ≤ P.axes := by unfold Problem.axes;omega
      omega
    · have := P.extents.1
      omega
  have t := sum_le_sum (s := univ) fun j _ => per j
  rw [sum_const,card_univ,smul_eq_mul] at t
  refine t.trans ((Nat.mul_le_mul_right _ P.extents.2.1).trans_eq ?_)
  ring

theorem split_slot (hn : n ≤ P.budget) : a.splitOps ≤ P.profileWork := by
  have h : 2 ≤ P.axes := by
    have : 0 < Fintype.card J := Fintype.card_pos
    have e := P.extents.2.2.1
    omega
  refine (a.split_bound hn).trans ?_
  calc
    132*P.axes^3 ≤ 128*P.axes^3*P.axes^3 := by
      rw [mul_right_comm 128]
      apply Nat.mul_le_mul_right
      have : 2^3 ≤ P.axes^3 := Nat.pow_le_pow_left h 3
      omega
    _ = P.profileWork := by unfold Problem.profileWork;ring

end FixedPoint.Store
