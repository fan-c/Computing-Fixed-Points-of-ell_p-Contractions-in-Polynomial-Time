import Machine.MTGraph

namespace FixedPoint.Binary


namespace Machine

def act (f : Heads → Four Edit) : Machine where
  Q := Option (Four Edit)
  start := none
  step
    | none,h => (.move (phase first (f h) h),some (some (f h)))
    | some u,h => (.move (phase second u h),none)

def seq (M N : Machine) : Machine where
  Q := M.Q ⊕ N.Q
  start := .inl M.start
  step
    | .inl i,h => Prod.map id (extend Sum.inl (some (.inr N.start))) (M.step i h)
    | .inr j,h => Prod.map id (extend Sum.inr none) (N.step j h)

def branch (p : Heads → Bool) (M N : Machine) : Machine where
  Q := Option (M.Q ⊕ N.Q)
  start := none
  step
    | none,h => (.move (rest h),some (some (if p h then .inl M.start else .inr N.start)))
    | some (.inl i),h => Prod.map id (extend (some ∘ Sum.inl) none) (M.step i h)
    | some (.inr i),h => Prod.map id (extend (some ∘ Sum.inr) none) (N.step i h)

def loop (p : Heads → Bool) (M : Machine) : Machine where
  Q := Option M.Q
  start := none
  step
    | none,h => (.move (rest h),if p h then some (some M.start) else none)
    | some q,h => Prod.map id (extend some (some none)) (M.step q h)

def exchange : Machine where
  Q := Unit
  start := ()
  step _ _ := (.wire,none)

end Machine

def compile : Cmd → Machine
  | .act f => .act f
  | .seq a b => .seq (compile a) (compile b)
  | .branch p a b => .branch p (compile a) (compile b)
  | .loop p a => .loop p (compile a)
  | .exchange => .exchange

variable {x y : Cmd} {s t u : Store} {l r : Log} {m n : ℕ}

theorem actionRuns (s : Store) (f : Heads → Four Edit) :
    Runs (.act f) s (update f s) [] 2 := by
  unfold Runs
  rw [← edit_all]
  refine Path.more (j:=[]) (k:=[]) (n:=1) (m:=1) rfl .localStep ?_
  exact Path.more (n:=1) (m:=0) (j:=[]) (k:=[]) rfl .localStep .done

theorem pairRuns {M N : Machine} (a : Runs M s t l n) (b : Runs N t u r m) :
    Runs (.seq M N) s u (l++r) (n+m) := by
  have f : Plug M (.seq M N) Sum.inl (some (.inr N.start)) := fun _ _ => rfl
  have g : Plug N (.seq M N) Sum.inr none := fun _ _ => rfl
  exact (Path.embed a f).join (Path.embed b g)

end FixedPoint.Binary
