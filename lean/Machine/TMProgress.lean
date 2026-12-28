import Machine.TMCodec

namespace FixedPoint.TM
variable {w k n : ℕ} {s t : State} {o : Op} {h : Tape}

theorem scan_inside {v : Tape} (e : scan n h = some v) : n ≤ h.length := by
  induction n generalizing h with
  | zero => omega
  | succ n ih =>
    cases h with
    | nil => simp [scan] at e
    | cons => exact Nat.succ_le_succ (ih e)

theorem read_inside {a : ℚ} (e : read w n h = some a) : n ≤ h.length := by
  cases z : scan n h with
  | none => simp [read,z] at e
  | some => exact scan_inside z

theorem gathered {l : List ℕ} {v : Tape} (e : gather w h l = some v) :
    l.length*span w = v.length ∧ ∀ i ∈ l, i ≤ h.length := by
  induction l generalizing v with
  | nil => simp [gather] at e;subst v;simp
  | cons i is ih =>
    cases a : read w i h with
    | none => simp [gather,a] at e
    | some q =>
      cases f : gather w h is with
      | none => simp [gather,a,f] at e
      | some r =>
        simp [gather,a,f] at e;subst v
        obtain ⟨b,c⟩ := ih f
        simp [add_mul,b,add_comm,read_inside a];exact c

structure Safe (w k : ℕ) (s : State) : Prop where
  stack : ∀ a ∈ s.stack, widthOK w a
  bus : ∀ p ∈ s.bus, Sized k p

structure Move (w k : ℕ) (s t : State) : Prop where
  safe : Safe w k t
  monotone : s.heap.length ≤ t.heap.length
  grows : t.stack.length ≤ s.stack.length+1
  eats : s.bus.length ≤ t.bus.length+1

theorem pop {x : ℚ} {a : List ℚ} {b : List Packet} (u : Safe w k ⟨h,x::a,b⟩) :
    Safe w k ⟨h,a,b⟩ :=
  ⟨fun q e => u.stack q (List.mem_cons_of_mem _ e),u.bus⟩

theorem stow {a : List ℚ} {b : List Packet} {x : ℚ}
    (u : Safe w k ⟨h,a,b⟩) (e : push w h a b x = some t) :
    Move w k ⟨h,a,b⟩ t ∧ widthOK w x := by
  by_cases v : widthOK w x
  · simp [push,v] at e
    subst t
    refine ⟨⟨⟨?_,u.bus⟩,le_rfl,le_rfl,Nat.le_succ _⟩,v⟩
    intro q h
    exact (List.mem_cons.mp h).elim (fun a => a.symm ▸ v) (u.stack q)
  · simp [push,v] at e

theorem unpop {x : ℚ} {a : List ℚ} {b : List Packet}
    (u : Move w k ⟨h,a,b⟩ t) : Move w k ⟨h,x::a,b⟩ t :=
  ⟨u.safe,u.monotone,u.grows.trans (Nat.le_succ _),u.eats⟩

theorem progress (u : Safe w k s) (e : step w o s = some t) :
    Move w k s t ∧ (w < k → s.heap.length ≤ k → cost o ≤ k → Valid k o) := by
  have z : 0 < 2^k := Nat.two_pow_pos _
  have lo : k < 2^k := Nat.lt_two_pow_self
  rcases s with ⟨h,a,b⟩
  cases o with
  | load i =>
    cases v : read w i h with
    | none => simp [step,v] at e
    | some q =>
      simp [step,v] at e
      refine ⟨(stow u e).1,fun _ d _ => ?_⟩
      have l := ((read_inside v).trans d).trans_lt lo
      simp [Valid,header,l,z]
  | lit i =>
    have h := stow u (x:=(i:ℚ)) e
    refine ⟨h.1,fun lt _ _ => ?_⟩
    have f : i ≤ 2^w := by simpa using h.2.1
    have v := f.trans_lt (Nat.pow_lt_pow_right (by decide : 1 < 2) lt)
    simp [Valid,header,z,v]
  | bin op =>
    match a with
    | [] | [_] => simp [step] at e
    | y::x::a =>
      refine ⟨unpop (unpop (stow (pop (pop u)) (x:=opQ op x y) e).1),?_⟩
      cases op <;> simp [Valid,header,z]
  | check yes =>
    cases a with
    | nil => simp [step] at e
    | cons x a =>
      simp only [step] at e
      by_cases eq : x = (if yes then (1:ℚ) else 0)
      · rw [if_pos eq,Option.some.injEq] at e;subst t
        refine ⟨⟨pop u,le_rfl,by simp;omega,Nat.le_succ _⟩,?_⟩
        cases yes <;> simp [Valid,header,z]
      · rw [if_neg eq] at e;contradiction
  | round yes =>
    cases a with
    | nil => simp [step] at e
    | cons x a =>
      refine ⟨unpop (stow (pop u) (x:=roundQ yes x) e).1,?_⟩
      cases yes <;> simp [Valid,header,z]
  | power dyn d =>
    have v : cost (.power dyn d) ≤ k → Valid k (.power dyn d) := by
      intro c
      have : d < 2^k := (Nat.le_of_succ_le c).trans_lt lo
      cases dyn <;> simp [Valid,header,z,this]
    refine ⟨?_,fun _ _ => v⟩
    cases dyn with
    | false =>
      cases a with
      | nil => simp [step] at e
      | cons x a =>
        cases g : rep w x d with
        | none => simp [step,g] at e
        | some q => simp [step,g] at e;exact unpop (stow (pop u) e).1
    | true =>
      match a with
      | [] | [_] => simp [step] at e
      | y::x::a =>
        by_cases eq : y = d
        · cases g : rep w x d with
          | none => simp [step,g,eq] at e
          | some q => simp [step,g,eq] at e;exact unpop (unpop (stow (pop (pop u)) e).1)
        · simp [step,eq] at e
  | save =>
    cases a with
    | nil => simp [step] at e
    | cons x a =>
      simp [step] at e;subst t
      exact ⟨⟨⟨(pop u).stack,u.bus⟩,by simp,by simp;omega,Nat.le_succ _⟩,by simp [Valid,header,z]⟩
  | receive tag args len =>
    cases b with
    | nil => simp [step] at e
    | cons p b =>
      cases g : gather w h args with
      | none => simp [step,g] at e
      | some rq =>
        by_cases f : p.tag = tag ∧ p.request = rq ∧ p.answer.length = len
        · simp [step,g,f] at e
          subst t
          refine ⟨⟨⟨u.stack,fun q a => u.bus q (List.mem_cons_of_mem _ a)⟩,
            by simp,Nat.le_succ _,le_rfl⟩,fun _ d _ => ?_⟩
          obtain ⟨v,r⟩ := u.bus p List.mem_cons_self
          rw [f.1] at v
          rw [f.2.1,f.2.2] at r
          obtain ⟨l,y⟩ := gathered g
          have m : args.length ≤ args.length*span w := Nat.le_mul_of_pos_right _ (by unfold span;omega)
          exact ⟨v.trans_lt lo,show len < 2^k by omega,show args.length ≤ k by omega,
            fun i a => (y i a).trans d⟩
        · simp [step,g,f] at e

theorem direction {l : List Op} (u : Safe w k s) (e : run w l s = some t) :
    s.heap.length ≤ t.heap.length ∧ s.bus.length ≤ t.bus.length + work l := by
  induction l generalizing s with
  | nil => simp [run] at e;subst t;simp
  | cons o l ih =>
    cases v : step w o s with
    | none => simp [run,v] at e
    | some a =>
      simp [run,v] at e
      have m := (progress u v).1
      obtain ⟨x,y⟩ := ih m.safe e
      have p : 1 ≤ cost o := by cases o <;> simp [cost]
      exact ⟨m.monotone.trans x,by rw [work_cons];have := m.eats;omega⟩

end FixedPoint.TM
