import Machine.SimKeep

noncomputable section
namespace FixedPoint.Online.Proof.Walk
open One.Paper Bits.Signed Cells Check
variable {S : Type} {p : Env S} [NeZero p.x.d] {P : One.Input (Fin p.x.d)}
  {w : Fin p.x.d → Raw} {a u : Point S} {i m level : ℕ} {g : Bundle (p:=p) P w}
  {order : Ranks a m g.c.A}

def plusOne (u : Point S) (i : ℕ) :=
  (u.set "a" i).set "kept" (num u "kept"+1)

/-- Arithmetic and array effects required of the screen. No service
precondition, control choice, or hit guarantee is assumed here. -/
structure ScanMath (order : Ranks a m g.c.A) (boxed : Heap → Prop) where
  R : ℕ → Heap → Prop
  start : ∃ v, Front p resetScreen a v ∧ R 0 v.mem.heap ∧ num v "size" = m ∧
    num v "hit" = 0 ∧ num v "kept" = 0
  tests : ∀ i, i < m → ∀ u : Point S, R i u.mem.heap →
    num u "cutoff" = num a "cutoff" ∧ Cells.mass u i = Cells.mass a i
  drop : ∀ i, i < m → ∀ u : Point S, R i u.mem.heap → ¬ accepted a i →
    R (i+1) (u.set "a" i).mem.heap
  sample : ∀ i, i < m → ∀ u : Point S, R i u.mem.heap → num u "kept" = order.total i →
    ∀ k, order.position k = i →
    ∃ v xs, Front p (makeSite (r "a") "old") (plusOne u i) v ∧ v.past = u.past ∧
      Site p P (g.x k) v xs ∧
      ∀ b : Point S, b.mem.heap = v.mem.heap →
        vector p.x.d b.mem.reply = (device P p.x.snap).O (g.x k) →
        ∃ o, Front p computeNorm b o ∧ o.past = b.past ∧
          Updated u o i xs ∧ num o "d" = p.x.d ∧ num o "eps" = p.x.eps ∧
          num o "grid" = 2^(plan P).bits ∧
          (num o "norm":ℝ) = One.dist₁ ((device P p.x.snap).feed.Y (g.x k)) (g.x k) ∧
          R (i+1) o.mem.heap ∧ R (i+1) (record o i).mem.heap
  bounds : ∀ v : Point S, R m v.mem.heap → num v "d" = p.x.d ∧ boxed v.mem.heap

variable {boxed : Heap → Prop}

theorem scanStep (he : (p.x.eps:ℝ) = P.ε) (size : Fits (p:=p) P level)
    (maps : MapLaw P.F p.o) (work : ScanMath (p:=p) order boxed)
    (width : m ≤ p.W) (hi : i < m) (ready : work.R i u.mem.heap)
    (hist : HistoryAt (p:=p) order i u) :
    ∃ o, Runs p visitOld (u.set "a" i) o ∧
      work.R (i+1) o.mem.heap ∧ HistoryAt (p:=p) order (i+1) o := by
  obtain ⟨cut,mass⟩ := work.tests i hi u ready
  have flag : val (u.set "a" i).mem cutoffTest = 1 ↔ accepted a i := by
    change (if num u "cutoff" ≤ Cells.mass u ⌊(i:ℚ)⌋₊ then (1:ℚ) else 0) = 1 ↔ _
    simp [Nat.floor_natCast,mass,cut,accepted]
  by_cases ok : accepted a i
  · obtain ⟨k,pos⟩ := (order.exact i hi).mp ok
    have kept : order.total i+1 ≤ p.W := by
      rw [← order.plus i k pos]
      have z : order.total (i+1) ≤ order.total m := Finset.sum_le_sum fun j _ => by
        split_ifs <;> omega
      rw [order.last] at z
      have small := g.small
      rw [Fintype.card_fin] at small
      exact z.trans (small.trans (by
        have l := (messages (Tariff.Signed.capacity P)).1.trans
          ((le_max_left _ _).trans size.2)
        have d := (Tariff.Signed.fits P).axes
        rw [Fintype.card_fin] at d
        omega))
    have count : Runs p (inc "kept" 1) (u.set "a" i) (plusOne u i) := by
      apply Runs.set rfl
      change bitsOK p.W (num u "kept"+1)
      rw [hist.count,← Nat.cast_one (R:=ℚ),← Nat.cast_add]
      exact fit_nat (p:=p) kept
    obtain ⟨v,xs,site,hist',msg,post⟩ := work.sample _ hi u ready hist.count k pos
    obtain ⟨b,called,frame,reply,logged,okMsg⟩ := query size maps site msg (g.cube k)
    obtain ⟨o,appended,past,data,dim,eps,grid,norm,off,onFlag⟩ := post b frame reply
    have earlier : ∀ q ∈ u.past, q ∈ o.past := by
      intro q e
      rw [past,logged,hist']
      exact List.mem_cons_of_mem _ e
    have check := threshold (g:=g) (k:=k) he dim eps grid norm
    obtain ⟨r,run,whereAt,after⟩ := hist.next pos data (hi.le.trans width)
      check msg.len msg.logical earlier ⟨_,by rw [past,logged];exact List.mem_cons_self,okMsg⟩
    refine ⟨r,ifYes (flag.mpr ok) ?_,?_,after⟩
    · exact (Front.cons count (.cons called (appended.append (.cons run .nil)))).blockRun
    rcases whereAt with rfl|rfl
    · exact off
    · exact onFlag
  exact ⟨_,ifNo (mt flag.mp ok),work.drop _ hi u ready ok,hist.drop hi ok⟩

theorem wholeScreen (he : (p.x.eps:ℝ) = P.ε) (size : Fits (p:=p) P level)
    (maps : MapLaw P.F p.o) (work : ScanMath (p:=p) order boxed)
    (room : m ≤ p.K) (width : m ≤ p.W) :
    ∃ v, Front p screening a v ∧ Seen (p:=p) g v ∧ boxed v.mem.heap := by
  obtain ⟨v,beginning,ready,numRows,hit,kept⟩ := work.start
  have init : HistoryAt (p:=p) order 0 v :=
    ⟨by rw [order.first,kept,Nat.cast_zero],.inl hit,by simp,by simp [hit]⟩
  have count : ⌊val v.mem (r "size")⌋₊ = m := by rw [reg,numRows,Nat.floor_natCast]
  let R := fun j (b : Point S) => work.R j b.mem.heap ∧ HistoryAt (p:=p) order j b
  obtain ⟨z,run,result,h⟩ := iterate (s:="a") (R:=R) count room ⟨ready,init⟩
    (fun _ hi _ t => scanStep he size maps work width hi t.1 t.2)
  have regs := work.bounds z result
  exact ⟨z,beginning.append (.cons run .nil),h.seen regs.1,regs.2⟩

end FixedPoint.Online.Proof.Walk
