import FixedPoint.SignedTables
import FixedPoint.Simplex

/-! A replayable resource trace. Matrix assembly has its own charge
using the actual format at the call site. The last two LP arguments
are its column and row dimensions. No optimizer work is charged again. -/
noncomputable section
namespace FixedPoint

inductive Task where
  | setup | grid | partition | median | signs | residuals | tangent
  | screen | fine | coarse | score | update | tests | trim | idle

inductive Bill where
  | work (what : Task) (slots : ℕ)
  | query (count : ℕ)
  | lp (count columns rows : ℕ)
  | seq (a b : Bill)

namespace Bill

def queries : Bill → ℕ
  | .query n => n
  | .seq a b => a.queries + b.queries
  | _ => 0

def programs : Bill → ℕ
  | .lp n _ _ => n
  | .seq a b => a.programs + b.programs
  | _ => 0

def ops : Bill → ℕ
  | .work _ k => k
  | .query _ => 0
  | .lp n c r => n*Cost.matrix c r
  | .seq a b => a.ops + b.ops

def fits (C R : ℕ) : Bill → Prop
  | .lp _ c r => c ≤ C ∧ r ≤ R
  | .seq a b => a.fits C R ∧ b.fits C R
  | _ => True

structure Check (a : Bill) (C R q l k : ℕ) : Prop where
  queries : a.queries = q
  programs : a.programs = l
  shape : a.fits C R
  scalar : a.ops ≤ k + l*Cost.matrix C R

variable {a b : Bill} {C R q l k q' l' k' : ℕ}

theorem Check.seq (ha : a.Check C R q l k) (hb : b.Check C R q' l' k') :
    (a.seq b).Check C R (q+q') (l+l') (k+k') := by
  refine ⟨congrArg₂ (· + ·) ha.queries hb.queries,congrArg₂ (· + ·) ha.programs hb.programs,
    ⟨ha.shape,hb.shape⟩,?_⟩
  apply (Nat.add_le_add ha.scalar hb.scalar).trans_eq
  ring

theorem Check.work (t : Task) (n : ℕ) : (Bill.work t n).Check C R 0 0 n :=
  ⟨rfl,rfl,trivial,Nat.le_add_right _ _⟩

theorem Check.query (n : ℕ) : (Bill.query n).Check C R n 0 0 :=
  ⟨rfl,rfl,trivial,Nat.zero_le _⟩

theorem Check.lp (n : ℕ) {c r : ℕ} (hc : c ≤ C) (hr : r ≤ R) :
    (Bill.lp n c r).Check C R 0 n 0 := by
  refine ⟨rfl,rfl,⟨hc,hr⟩,?_⟩
  rw [ops,zero_add]
  unfold Cost.matrix
  gcongr

theorem Check.raise (ha : a.Check C R q l k) (e : k ≤ k') : a.Check C R q l k' :=
  ⟨ha.queries,ha.programs,ha.shape,ha.scalar.trans (Nat.add_le_add_right e _)⟩

end Bill

namespace One.Machine

abbrev Receipt (d q l k : ℕ) := {a : Bill //
  a.Check (poolLimit d) (Simplex.rows (poolLimit d) d) q l k}

variable {d q l k u v w : ℕ}

def beginWalk (d : ℕ) : Receipt d 0 0 0 := ⟨_,Bill.Check.work .idle 0⟩

def idle (r : Receipt d q l k) : Receipt d q l (k+1) :=
  ⟨_,r.property.seq (.work .idle 1)⟩

def issued (r : Receipt d q l k) {m n : ℕ} (hm : m ≤ poolLimit d) (hn : n = m)
    (res tan extra : ℕ) : Receipt d (q+m) (l+1+n) (k+(32+res+tan+extra)) := by
  let C := poolLimit d
  let R := Simplex.rows C d
  have hr : Simplex.rows m d ≤ R := by unfold R C Simplex.rows;omega
  have first : (Bill.lp 1 m (Simplex.rows m d)).Check C R 0 1 0 := .lp _ hm hr
  have sw : (Bill.lp m m (Simplex.rows m d)).Check C R 0 m 0 := .lp _ hm hr
  have p := (((((((r.property.seq (.work .signs 32)).seq (.query m)).seq
    (.work .residuals res)).seq (.work .tangent tan)).seq first).seq (.work .tangent extra)).seq sw)
  rw [hn]
  simp only [Nat.add_zero] at p
  rw [show k+(32+res+tan+extra) = k+32+res+tan+extra by omega]
  exact ⟨_,p⟩

def inspected (r : Receipt d q l k) (tests cost fee : ℕ) :
    Receipt d (q+tests) l (k+q*cost+fee) := by
  have p := ((r.property.seq (.work .grid (q*cost))).seq (.query tests)).seq (.work .tests fee)
  simp only [Nat.add_zero] at p
  exact ⟨_,p⟩

def accepted (r : Receipt d q l k) (post : ℕ) : Receipt d q l (k+post) :=
  ⟨_,r.property.seq (.work .trim post)⟩

def refreshed (r : Receipt d q l k) (post refresh : ℕ) (s : Receipt d u v w) :
    Receipt d (q+u) (l+v) (k+post+refresh+w) :=
  ⟨_,((r.property.seq (.work .trim post)).seq (.work .update refresh)).seq s.property⟩

end One.Machine
end FixedPoint
