import Machine.MTActions

namespace FixedPoint.Binary

open Online
variable {I : Type} {u : I → Tree} {a b : I → ℕ} {m : I → Mem} {x y : I → Key}
  {h : I → Heap} {z : I → List ℚ}

variable {f : I → Online.Frame} {t : I → List Online.Frame} {v : I → Input}


theorem Has.again (k : ℕ) (s : String) (g : E) (body : C)
    (inp : Has u v) (ts : Has u t) (mem : Has u m) (idx : Has u a) (rem : Has u b) :
    Has u (fun i => eventCode (v i) (dispatch (ceiling (v i) k) (ceiling (v i) k)
      (m i) (t i) (.iter s (a i) (b i) g body))) := by
  have back := Has.loopFrame s g body (idx.add (.const _ 1)) (rem.sub (.const _ 1))
  have cand := mem.pushCell (.const _ ⟨s,0,0,0⟩) idx.qCast
  have keep := inp.next ((Has.const _ (.exec body : Online.Frame)).cons (back.cons ts)) cand
  have exit := inp.next ts mem
  have go := (cand.val g).qEq (.const _ 1)
  refine (rem.zero.ite exit (go.ite keep exit)).congr fun i => ?_
  cases b i with
  | zero => rfl
  | succ n =>
    simp only [dispatch,Nat.succ_ne_zero,decide_false,Bool.false_eq_true,if_false,
      decide_eq_true_eq,Nat.succ_sub_one]
    split <;> rfl

theorem Has.dispatch (k : ℕ) (inp : Has u v) (top : Has u f) (ts : Has u t)
    (mem : Has u m) (ok : ∀ i, label (f i) ∈ table)
    (live : ∀ i, Online.dispatch (ceiling (v i) k) (ceiling (v i) k) (m i) (t i) (f i) ≠ .error) :
    Has u (fun i => eventCode (v i)
      (Online.dispatch (ceiling (v i) k) (ceiling (v i) k) (m i) (t i) (f i))) := by
  apply top.select ok
  intro r _ J j e
  cases r with
  | run c =>
    have d (i : J) : f (j i) = .exec c := by
      have h := e i
      cases p : f (j i) <;> rw [p,label] at h
      · cases h;rfl
      contradiction
    have h := Has.exec k c (inp.reindex j) (ts.reindex j) (mem.reindex j)
      (fun i => by rw [← d];exact live _)
    exact h.congr fun i => by rw [d]
  | back s g b =>
    have d (i : J) : f (j i) =
        .iter s (counters (f (j i))).1 (counters (f (j i))).2 g b := by
      have h := e i
      cases p : f (j i) <;> rw [p,label] at h
      · contradiction
      cases h;rfl
    have t := top.frame.snd.reindex j
    have h := Has.again k s g b (inp.reindex j) (ts.reindex j) (mem.reindex j) t.fst t.snd
    exact h.congr fun i => by
      conv => rhs;rw [d]

theorem Has.step {w : I → Online.State} (k : ℕ) (inp : Has u v)
    (ts : Has u (fun i => (w i).todo)) (mem : Has u (fun i => (w i).mem))
    (ok : ∀ i, ∀ f ∈ (w i).todo, label f ∈ table)
    (live : ∀ i, Online.step (ceiling (v i) k) (ceiling (v i) k) (w i) ≠ .error) :
    Has u (fun i => eventCode (v i)
      (Online.step (ceiling (v i) k) (ceiling (v i) k) (w i))) := by
  have n (i : I) : (w i).todo ≠ [] := by
    intro e
    exact live i (by simp [Online.step,e])
  have a := ts.split n
  have d (i : I) : Online.step (ceiling (v i) k) (ceiling (v i) k) (w i) =
      Online.dispatch (ceiling (v i) k) (ceiling (v i) k) (w i).mem (w i).todo.tail
        ((w i).todo.head (n i)) := by
    unfold Online.step
    conv => lhs; rw [← List.cons_head_tail (n i)]
  refine (Has.dispatch k inp a.fst a.snd mem (fun i => ok i _ (List.head_mem _))
    (fun i => by rw [← d];exact live i)).congr fun i => ?_
  rw [d]

end FixedPoint.Binary
