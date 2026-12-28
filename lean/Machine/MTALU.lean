import Machine.MTRational

namespace FixedPoint.Binary

variable {I : Type} {u : I → Tree} {a b : I → ℕ} {x : I → ℤ} {r s : I → ℚ}


theorem Has.qLe (h : Has u r) (l : Has u s) : Has u (fun i => decide (r i ≤ s i)) := by
  refine (l.qSub h).rat.fst.zz.snd.zero.congr fun i => ?_
  simp [Int.toNat_eq_zero,Rat.num_nonneg,sub_nonneg]

theorem Has.qEq (h : Has u r) (l : Has u s) : Has u (fun i => decide (r i = s i)) :=
  ((h.qLe l).and (l.qLe h)).congr fun _ => by simp [le_antisymm_iff]

theorem Has.qLt (h : Has u r) (l : Has u s) : Has u (fun i => decide (r i < s i)) :=
  (l.qLe h).not.congr fun _ => by simp [← not_le]

theorem Has.conversion (t : Bool) (h : Has u r) :
    Has u (fun i => (TM.roundQ t (r i):ℚ)) := by
  cases t
  · exact h.qFloor.qCast
  exact h.qCeil.qCast

theorem Has.qFlag {p : I → Bool} (h : Has u p) : Has u (fun i => if p i then (1:ℚ) else 0) :=
  h.ite (.const _ 1) (.const _ 0)

/-- Every opcode is realized by a finite transition table even on zero
divisors. The cost includes reduction to canonical numerator and denominator. -/
theorem Has.alu (op : Tariff.Bin) (h : Has u r) (l : Has u s) :
    Has u (fun i => TM.opQ op (r i) (s i)) := by
  have a := h.qEq (.const _ 1)
  have b := l.qEq (.const _ 1)
  cases op with
  | add => exact h.qAdd l
  | sub => exact h.qSub l
  | mul => exact h.qMul l
  | div => exact h.qDiv l
  | min => exact ((h.qLe l).ite h l).congr fun _ => by simp [TM.opQ,min_def]
  | max => exact ((h.qLe l).ite l h).congr fun _ => by simp [TM.opQ,max_def]
  | le => exact (h.qLe l).qFlag.congr fun _ => by simp [TM.opQ]
  | lt => exact (h.qLt l).qFlag.congr fun _ => by simp [TM.opQ]
  | eq => exact (h.qEq l).qFlag.congr fun _ => by simp [TM.opQ]
  | and => exact (a.and b).qFlag.congr fun _ => by simp [TM.opQ]
  | or => exact (a.or b).qFlag.congr fun _ => by simp [TM.opQ]

end FixedPoint.Binary
