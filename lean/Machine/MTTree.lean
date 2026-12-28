import Machine.MTLower

namespace FixedPoint.Binary


/-- Prefix encoding with no unbounded alphabet or length oracle. -/
inductive Tree
  | tip
  | fork (left right : Tree)
  deriving DecidableEq

def Tree.bits : Tree → Word
  | .tip => [false]
  | .fork a b => true :: (a.bits ++ b.bits)

def Tree.size (x : Tree) := x.bits.length

@[simp] theorem Tree.tip_size : tip.size = 1 := rfl
@[simp] theorem Tree.fork_size (a b : Tree) : (fork a b).size = a.size + b.size + 1 := by
  simp [size,bits]

theorem Tree.nonempty (a : Tree) : 0 < a.size := by cases a <;> simp

theorem Tree.unique {a b : Tree} {s t : Word}
    (h : a.bits ++ s = b.bits ++ t) : a=b ∧ s=t := by
  induction a generalizing b s t with
  | tip => cases b <;> simp [bits] at h ⊢;exact h
  | fork a z l r =>
    cases b with
    | tip => simp [bits] at h
    | fork c d =>
      simp only [bits,List.cons_append,List.append_assoc,List.cons.injEq,true_and] at h
      obtain ⟨rfl,g⟩ := l h
      obtain ⟨rfl,rfl⟩ := r g
      exact ⟨rfl,rfl⟩

/-- Scan one whole encoded value off A, adding each bit to B, C,
or neither. D counts the outstanding child slots. -/
inductive Dest | b | c | none

def deliver (d : Dest) (v : Bool) : Four Edit :=
  ⟨.take,match d with | .b => .put v | _ => .keep,
    match d with | .c => .put v | _ => .keep,
    if v then .put false else .take⟩

def scanning (d : Dest) := Cmd.loop (fun h => h.d.isSome)
  (.act fun h => deliver d (test h))
def scan (d : Dest) := Cmd.act (fun _ => ⟨.keep,.keep,.keep,.put false⟩) ;;ₜ scanning d

def scatter (d : Dest) (x m b c t : Word) : Store :=
  ⟨m,match d with | .b => x++b | _ => b,match d with | .c => x++c | _ => c,t⟩

theorem scatter_cons (d : Dest) (v : Bool) (x m b c t : Word) :
    update (fun h => deliver d (test h)) (scatter d x (v::m) b c (false::t)) =
      scatter d (v::x) m b c (if v then false::false::t else t) := by
  cases d <;> cases v <;> rfl

end FixedPoint.Binary
