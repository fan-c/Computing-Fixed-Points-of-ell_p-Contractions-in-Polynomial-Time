import Machine.MTCompile

namespace FixedPoint.Binary


variable {M N : Machine} {s t u : Store} {l r : Log} {m n : ℕ} {p : Heads → Bool}

theorem branchLeft (N : Machine) (h : p (heads s) = true) (a : Runs M s t l n) :
    Runs (.branch p M N) s t l (1+n) := by
  have f : Plug M (.branch p M N) (some ∘ Sum.inl) none := fun _ _ => rfl
  refine Path.more (j:=[]) (k:=l) (n:=1) ?_ (.rest _) (Path.embed a f)
  rw [read_image]
  simp [Machine.branch,h,extend]

theorem branchRight (M : Machine) (h : p (heads s) = false) (a : Runs N s t l n) :
    Runs (.branch p M N) s t l (1+n) := by
  have f : Plug N (.branch p M N) (some ∘ Sum.inr) none := fun _ _ => rfl
  refine Path.more (j:=[]) (k:=l) (n:=1) ?_ (.rest _) (Path.embed a f)
  rw [read_image]
  simp [Machine.branch,h,extend]

theorem repeatRun (h : p (heads s) = true) (a : Runs M s t l n) (b : Runs (.loop p M) t u r m) :
    Runs (.loop p M) s u (l++r) (1+n+m) := by
  have f : Plug M (.loop p M) some (some none) := fun _ _ => rfl
  rw [Nat.add_assoc]
  refine Path.more (j:=[]) (k:=l++r) (n:=1) ?_ (.rest _) ((Path.embed a f).join b)
  rw [read_image]
  simp [Machine.loop,h,extend]

theorem loopExit (M : Machine) (h : p (heads s) = false) :
    Runs (.loop p M) s s [] 1 := by
  refine Path.more (j:=[]) (k:=[]) (n:=1) (m:=0) ?_ (.rest _) .done
  rw [read_image]
  simp [Machine.loop,h]

theorem wireStep (s : Store) (y : Word) :
    Runs .exchange s {s with b := y} [(s.b,y)] 0 := by
  exact Path.more (j:=[(s.b,y)]) (k:=[]) (n:=0) (m:=0) rfl (.port rfl) .done

theorem Exec.lower {c : Cmd} (g : Exec c s t l n) : Runs (compile c) s t l n := by
  induction g with
  | act => exact actionRuns _ _
  | seq _ _ a b => exact pairRuns a b
  | yes h _ a => exact branchLeft _ h a
  | no h _ a => exact branchRight _ h a
  | tick h _ _ a b => exact repeatRun h a b
  | done h => exact loopExit _ h
  | ask => exact wireStep _ _
  | up _ le a => exact Path.up a le

end FixedPoint.Binary
