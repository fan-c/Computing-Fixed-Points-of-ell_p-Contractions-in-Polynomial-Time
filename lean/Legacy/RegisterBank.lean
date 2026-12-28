import Legacy.RegisterReward

/-! Materialize the full persistent state from the previous register
table, the new marks and the selected game ticket. The proof of
agreement is indexed by the exact Bank.advance transition. -/
noncomputable section
open Finset
namespace FixedPoint.Wire
open Code Draft Draft.View Density

variable {J : Type} [Fintype J] [Nonempty J] [DecidableEq J]
  {P : Problem J} {s : Scale (P.p-1) P.ζ} {n : ℕ}

structure Memory (a : Bank s n) where
  axis : ∀ j, Row (a.axis j).n
  correct : ∀ j, axis j = registers (a.axis j)

namespace Memory

def start (s : Scale (P.p-1) P.ζ) : Memory (Bank.start s) where
  axis j := ⟨fun i => left Profile.initial i,fun i => right Profile.initial i,fun _ => 1⟩
  correct j := by
    change Row.mk (fun i => left Profile.initial i) (fun i => right Profile.initial i)
      (fun _ => 1) = registers Profile.initial
    rw [show (fun i => left Profile.initial i) = fun i : Fin Profile.initial.n =>
          Profile.initial.edge i.val from funext fun i => (sorted _ i).1,
        show (fun i => right Profile.initial i) = fun i : Fin Profile.initial.n =>
          Profile.initial.edge (i.val+1) from funext fun i => (sorted _ i).2]
    rfl

variable {a : Bank s (n+1)} (u : Memory a) (t : a.view.Ticket s)

omit [Nonempty J] in
theorem all_reads {k : ℕ} {b : Bank s k} (m : Memory b) (j : J) (x : ℝ) :
    readAt (m.axis j) x = (b.axis j).read x ∧
    (cdf (b.axis j).n).used (load (m.axis j) x x) ≤ 18*(b.axis j).n+3 :=
  ⟨congrFun (pointwise _ _ (m.correct j)) x,(Code.run _ _).trans_eq (count _).1⟩

/-- A mean slot is filled from two finite CDF reads. -/
def means (j : J) (e : s.Edge) :=
  let L := a.view.C s j e
  (readAt (u.axis j) L.b - readAt (u.axis j) L.a)*a.view.height s j e

omit [Nonempty J] in
theorem means_eq (j : J) (e : s.Edge) : u.means j e = a.view.mean s j e := by
  rw [means,(u.all_reads j _).1,(u.all_reads j _).1]
  rfl

def oldRow (j : J) (i : Fin (t.push j).n) :=
  load (u.axis j) (left (t.push j) i) (right (t.push j) i)

def oldValue (j : J) (i : Fin (t.push j).n) :=
  (old (a.axis j).n).eval (u.oldRow t j i)

omit [Nonempty J] in
theorem oldValue_eq (j : J) (i : Fin (t.push j).n) :
    u.oldValue t j i = (a.axis j).f ((left (t.push j) i+right (t.push j) i)/2) := by
  rw [oldValue,oldRow,u.correct,(sorted _ i).1,(sorted _ i).2]
  exact inherited (a.axis j) (t.push j) (fun _ h => mem_union_left _ h) i

def ports (j : J) (i : Fin (t.push j).n) : Price.Addr J s.Edge t.A → ℝ
  | .mean k e => u.means k e
  | r => Price.ports t (u.oldValue t j i) (left (t.push j) i) (right (t.push j) i) r

omit [Nonempty J] in
theorem read_slots (j : J) (i : Fin (t.push j).n) :
    u.ports t j i =
    Price.ports t (u.oldValue t j i) (left (t.push j) i) (right (t.push j) i) := by
  funext r
  cases r <;> first | rfl | exact u.means_eq _ _

def output (j : J) (i : Fin (t.push j).n) :=
  (Price.write t.label j).eval (u.ports t j i)

omit [Nonempty J] in
theorem output_eq (j : J) (i : Fin (t.push j).n) : u.output t j i = (t.push j).weight i.val := by
  rw [output,u.read_slots,Price.execute,u.oldValue_eq,(sorted _ i).1,(sorted _ i).2]
  rfl

def advance (hn : n+1 ≤ P.budget) (small : Budget s) :
    Memory (a.advance hn small t) where
  axis j := ⟨left (t.push j),right (t.push j),u.output t j⟩
  correct j := by
    change Row.mk (left (t.push j)) (right (t.push j)) (u.output t j) = registers (t.push j)
    rw [show left (t.push j) = fun i : Fin (t.push j).n =>
      (t.push j).edge i.val from funext fun i => (sorted _ i).1,
      show right (t.push j) = fun i : Fin (t.push j).n =>
      (t.push j).edge (i.val+1) from funext fun i => (sorted _ i).2,
      show u.output t j = fun i : Fin (t.push j).n =>
      (t.push j).weight i.val from funext fun i => u.output_eq t j i]
    rfl

def cellCost (j : J) (i : Fin (t.push j).n) :=
  (old (a.axis j).n).used (u.oldRow t j i) + (Price.write t.label j).used (u.ports t j i)
def updateCost := ∑ j, ((t.push j).orderedKeys.ops + ∑ i, u.cellCost t j i)

def knots (s : Scale (P.p-1) P.ζ) := P.budget*(3*(s.N+1)+1)+2
def passCost (s : Scale (P.p-1) P.ζ) :=
  Fintype.card J*(4*knots s ^ 2 + knots s*(8*knots s+3+
    Price.fee (Fintype.card J) (s.N+1) (dim s+1)))

omit [Nonempty J] in
theorem width {k : ℕ} (b : Bank s k) (j : J) :
    (b.axis j).keys.card ≤ knots s ∧ (b.axis j).n ≤ knots s := by
  have h := (b.size j).trans (Nat.mul_le_mul_right _ (Nat.sub_le _ _))
  have t := (b.axis j).size
  unfold Profile.n at t ⊢
  unfold knots
  omega

theorem paid (hn : n+1 ≤ P.budget) (small : Budget s) :
    u.updateCost t ≤ passCost s := by
  let z := a.advance hn small t
  unfold updateCost passCost
  refine le_trans (sum_le_sum (g := fun _ => 4*knots s^2 + knots s*(8*knots s+3+
    Price.fee (Fintype.card J) (s.N+1) (dim s+1))) fun j _ => ?_) (by simp)
  apply Nat.add_le_add
  · rw [Profile.ordered_ops]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (width z j).1 _)
  · have h : ∀ i, u.cellCost t j i ≤ 8*knots s+3+Price.fee (Fintype.card J) (s.N+1) (dim s+1) := by
      intro i
      apply Nat.add_le_add
      · exact ((Code.run _ _).trans_eq (count _).2).trans (Nat.add_le_add
          (Nat.mul_le_mul_left _ (width a j).2) le_rfl)
      · apply ((Code.run _ _).trans (Price.cost t.label j)).trans
        rw [Fintype.card_fin]
        unfold Price.fee
        have := t.small
        gcongr
    have r := sum_le_sum (s := univ) fun i _ => h i
    rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at r
    exact r.trans (Nat.mul_le_mul_right _ (width z j).2)

end Memory
end FixedPoint.Wire
