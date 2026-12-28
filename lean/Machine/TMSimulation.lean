import Machine.TMBinary

namespace FixedPoint.TM
variable {w k n : ℕ} {p : List Op} {o : Op} {s t : State}

theorem messageSpace {bs : List Packet} (u : ∀ p ∈ bs, Sized k p) :
    (bs.flatMap (packet k)).length ≤ bs.length*(4*k) := by
  induction bs with
  | nil => simp
  | cons a l ih =>
    have v := ih (fun p h => u p (List.mem_cons_of_mem _ h))
    have c := (u a List.mem_cons_self).2
    rw [List.flatMap_cons,List.length_append,List.length_cons,add_mul]
    have b : (packet k a).length ≤ 4*k := by
      simp only [packet,List.length_append,field_len];omega
    omega

theorem stackSpace (l : List ℚ) : (l.flatMap (pack w)).length = l.length * span w := by
  induction l with
  | nil => simp
  | cons a l ih => rw [List.flatMap_cons,List.length_append,pack_len,ih,List.length_cons,
      add_mul,one_mul,add_comm]

theorem live_bound (u : Safe w k s) (_z : w < k) (h : s.heap.length ≤ k)
    (a : s.stack.length ≤ k) (b : s.bus.length ≤ k) (p : List Op) :
    live (binary w k p s) ≤ k+k*span w+k*(4*k) := by
  have g := (messageSpace u.bus).trans (Nat.mul_le_mul_right _ b)
  unfold live binary
  simp only [stackSpace]
  exact Nat.add_le_add (Nat.add_le_add h (Nat.mul_le_mul_right _ a)) g

theorem copy_bound (z : w < k) (v : Valid k o) (h : s.heap.length ≤ k)
    (e : step w o s = some t) (p : List Op)
    (a : live (binary w k (o::p) s) ≤ k+k*span w+k*(4*k))
    (b : live (binary w k p t) ≤ k+k*span w+k*(4*k)) :
    transfer w o (binary w k (o::p) s) (binary w k p t) ≤ 64*(k+1)^3 := by
  have f : (binary w k (o::p) s).code.length-(binary w k p t).code.length ≤ 5+3*k+k*k := by
    simp only [binary,program,List.flatMap_cons,List.length_append,Nat.add_sub_cancel]
    exact op_len v
  have m := read_bound v h e
  refine (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add a b) f) m).trans ?_
  unfold span
  nlinarith [Nat.mul_le_mul_left k z.le,Nat.zero_le (k^3)]

/-- The two counters are computed by the executable interpreter itself.
The copy counter counts serialization, all crossed heap bits on
addressed reads, and instruction consumption. -/
theorem simulate (u : Safe w k s) (z : w < k)
    (a : s.stack.length + work p ≤ k) (b : t.bus = []) (h : t.heap.length ≤ k)
    (e : run w p s = some t) (fuel : work p ≤ n) :
    (program k p).length ≤ work p*(5+3*k+k*k) ∧
    ∃ copies ≤ work p * (64*(k+1)^3),
      drive w k n (binary w k p s) = some ⟨work p,copies,binary w k [] t⟩ := by
  induction p generalizing s n with
  | nil =>
    simp only [run,Option.some.injEq] at e
    subst t
    exact ⟨by simp [program],0,Nat.zero_le _,empty_run _ _ _ _⟩
  | cons o p ih =>
    have l := direction u e
    rw [b,List.length_nil,zero_add] at l
    have pos : 1 ≤ cost o := by cases o <;> simp [cost]
    rw [work_cons] at a fuel l ⊢
    cases n with
    | zero => omega
    | succ n =>
      cases g : step w o s with
      | none => simp [run,g] at e
      | some v =>
        simp only [run,g,Option.bind_some] at e
        have ha := l.1.trans h
        obtain ⟨m,valid⟩ := progress u g
        have vo := valid z ha (by omega)
        have va : v.stack.length + work p ≤ k := by have := m.grows;omega
        have vb := direction m.safe e
        rw [b,List.length_nil,zero_add] at vb
        obtain ⟨bound,c,ct,r⟩ := ih m.safe va e (n:=n) (by omega)
        have i := instruction vo u (by omega) (by omega) (by omega) g p
        have x := copy_bound z vo ha g p
          (live_bound u z ha (by omega) (by omega) _)
          (live_bound m.safe z (vb.1.trans h) (by omega) (by omega) _)
        refine ⟨?_,transfer w o (binary w k (o::p) s) (binary w k p v)+c,?_,?_⟩
        · rw [add_mul]
          exact (show (program k (o::p)).length = (encodeOp k o).length + (program k p).length by
            simp [program]) ▸ Nat.add_le_add ((op_len vo).trans (Nat.le_mul_of_pos_left _ pos)) bound
        · rw [add_mul]
          exact Nat.add_le_add (x.trans (Nat.le_mul_of_pos_left _ pos)) ct
        · rw [drive,if_neg (by simp [code_nonempty]),i]
          simp [r]

end FixedPoint.TM
