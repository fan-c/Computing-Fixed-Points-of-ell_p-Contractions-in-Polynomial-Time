import Machine.MTInput

namespace FixedPoint.Binary

open Online
variable {I : Type} {u : I → Tree} {a b : I → ℕ} {m : I → Mem} {x y : I → Key}
  {h : I → Heap} {z : I → List ℚ}


deriving instance DecidableEq for Tariff.Bin, E, Port, C

/-- There is one label for every subcommand and one return label for
each loop. The runtime frame carries just this number and two counters. -/
inductive Label
  | run (c : C)
  | back (a : String) (g : E) (body : C)
  deriving DecidableEq

def chart : C → List Label
  | .seq a b => .run (.seq a b) :: (chart a ++ chart b)
  | .cond t a b => .run (.cond t a b) :: (chart a ++ chart b)
  | .loop a n g b => .run (.loop a n g b) :: .back a g b :: chart b
  | c => [.run c]

def jumps : Label → List Label
  | .run (.seq a b) | .run (.cond _ a b) => [.run a,.run b]
  | .run (.loop a _ g b) => [.back a g b]
  | .back a g b => [.run b,.back a g b]
  | _ => []

theorem root_in (a : C) : Label.run a ∈ chart a := by cases a <;> simp [chart]

theorem chart_closed (a : C) : ∀ z ∈ chart a, ∀ w ∈ jumps z, w ∈ chart a := by
  induction a <;> simp only [chart,List.mem_cons,List.mem_append,List.not_mem_nil] <;>
    intro z hz w hw
  all_goals
    obtain rfl|hg := hz
    all_goals
      first
      | (simp only [jumps,List.mem_cons,List.not_mem_nil] at hw;grind [root_in,jumps])
      | grind [root_in,jumps]

def table := chart solver

def label : Online.Frame → Label
  | .exec c => .run c
  | .iter a _ _ g b => .back a g b
def counters : Online.Frame → ℕ × ℕ
  | .exec _ => (0,0)
  | .iter _ i n _ _ => (i,n)
def indexOf (z : Label) := table.idxOf z
instance : Form Online.Frame := ⟨fun f => form (indexOf (label f),counters f)⟩

theorem index_unique {x y : Label} (h : x ∈ table) (l : y ∈ table)
    (e : indexOf x = indexOf y) : x = y := (List.idxOf_inj h l).mp e

end FixedPoint.Binary
