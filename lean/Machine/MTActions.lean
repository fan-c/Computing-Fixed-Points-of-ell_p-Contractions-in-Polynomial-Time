import Machine.MTSelect

namespace FixedPoint.Binary

open Online
variable {I : Type} {u : I → Tree} {a b : I → ℕ} {m : I → Mem} {x y : I → Key}
  {h : I → Heap} {z : I → List ℚ}

variable {f : I → Online.Frame} {t : I → List Online.Frame} {v : I → Input}


theorem Has.state (inp : Has u v) (ts : Has u t) (mem : Has u m) :
    Has u (fun i => encoded (v i) ⟨t i,m i⟩) :=
  (mem.memory.snd.pair (inp.pair (ts.pair mem.memory.fst))).code

theorem Has.next (inp : Has u v) (ts : Has u t) (mem : Has u m) :
    Has u (fun i => eventCode (v i) (.next ⟨t i,m i⟩)) :=
  ((Has.const _ true).pair (inp.state ts mem)).code

theorem Has.ask (p : Port) (inp : Has u v) (ts : Has u t) (mem : Has u m) (packet : Has u z) :
    Has u (fun i => eventCode (v i)
      (.ask ⟨p,z i⟩ ⟨t i,⟨(m i).heap,[]⟩⟩)) :=
  (((Has.const _ true).pair ((Has.const _ (portId p)).pair packet)).pair
    (inp.pair (ts.pair mem.memory.fst))).code

theorem Has.result (_inp : Has u v) (packet : Has u z) :
    Has u (fun i => eventCode (v i) (.result (z i))) := by
  exact ((Has.const _ false).pair packet).code

theorem Has.exec (k : ℕ) (c : C) (inp : Has u v) (ts : Has u t) (mem : Has u m)
    (live : ∀ i, dispatch (ceiling (v i) k) (ceiling (v i) k) (m i) (t i) (.exec c) ≠ .error) :
    Has u (fun i => eventCode (v i)
      (dispatch (ceiling (v i) k) (ceiling (v i) k) (m i) (t i) (.exec c))) := by
  cases c with
  | skip => exact inp.next ts mem
  | seq a b => exact inp.next ((Has.const _ (.exec a : Online.Frame)).cons
      ((Has.const _ (.exec b : Online.Frame)).cons ts)) mem
  | cond g a b =>
    have d := (mem.val g).qEq (.const _ 1)
    have j := d.ite (.const _ (.exec a : Online.Frame)) (.const _ (.exec b : Online.Frame))
    refine (inp.next (j.cons ts) mem).congr fun i => ?_
    simp only [dispatch,decide_eq_true_eq]
    split <;> rfl
  | put s i j l value =>
    have a := Has.makeKey s (mem.val i).qFloor (mem.val j).qFloor (mem.val l).qFloor
    refine (inp.next ts (mem.pushCell a (mem.val value))).congr fun r => ?_
    have h := live r
    simp only [dispatch] at *
    split at h
    · rename_i e;rw [if_pos e]
    contradiction
  | guard g =>
    refine (inp.next ts mem).congr fun i => ?_
    have h := live i
    rw [dispatch] at h ⊢
    split at h
    · rename_i e;rw [if_pos e]
    contradiction
  | loop s bound g body =>
    have a := Has.loopFrame s g body (.const _ 0) (mem.val bound).qFloor
    refine (inp.next (a.cons ts) mem).congr fun i => ?_
    have h := live i
    simp only [dispatch] at h ⊢
    split at h
    · rename_i e;rw [if_pos e]
    contradiction
  | call p n =>
    have b : ∀ i, ⌊Online.val (m i) n⌋₊ ≤ ceiling (v i) k := by
      intro i
      have h := live i
      simp only [dispatch] at h
      split at h <;> first | assumption | contradiction
    have q := mem.data (mem.val n).qFloor ((inp.capLow k).mono b)
    exact (Has.ask p inp ts mem q).congr fun i => by simp only [dispatch,if_pos (b i)]
  | finish n =>
    have b : ∀ i, ⌊Online.val (m i) n⌋₊ ≤ ceiling (v i) k := by
      intro i
      have h := live i
      simp only [dispatch] at h
      split at h <;> first | assumption | contradiction
    have q := mem.data (mem.val n).qFloor ((inp.capLow k).mono b)
    exact (inp.result q).congr fun i => by simp only [dispatch,if_pos (b i)]

end FixedPoint.Binary
