import Machine.OnlineCore

namespace FixedPoint.Binary


/-- Each word starts at its head. All cells to its left are blank. -/
abbrev Word := List Bool

structure Four (α : Type) where
  a : α
  b : α
  c : α
  d : α
  deriving DecidableEq, Fintype

abbrev Store := Four Word
abbrev Heads := Four (Option Bool)
abbrev Log := List (Word × Word)

def fresh (x : Word) : Store := ⟨x,[],[],[]⟩
def heads (s : Store) : Heads :=
  ⟨s.a.head?,s.b.head?,s.c.head?,s.d.head?⟩

inductive Edit
  | keep | take | put (v : Bool)
  deriving DecidableEq, Fintype

def edit : Edit → Word → Word
  | .keep,x => x
  | .take,x => x.tail
  | .put b,x => b :: x

def update (f : Heads → Four Edit) (s : Store) : Store :=
  let u := f (heads s)
  ⟨edit u.a s.a,edit u.b s.b,edit u.c s.c,edit u.d s.d⟩

/-- Finite tests and writes. An exchange replaces tape B only. -/
inductive Cmd
  | act (f : Heads → Four Edit)
  | seq (x y : Cmd)
  | branch (p : Heads → Bool) (x y : Cmd)
  | loop (p : Heads → Bool) (x : Cmd)
  | exchange

infixr:60 " ;;ₜ " => Cmd.seq

/-- Upper bounds in head transitions. One action uses two physical
steps, including the move onto a blank cell needed by a push. -/
inductive Exec : Cmd → Store → Store → Log → ℕ → Prop
  | act {f s} : Exec (.act f) s (update f s) [] 2
  | seq {x y s t u l r n m} (a : Exec x s t l n) (b : Exec y t u r m) :
      Exec (x ;;ₜ y) s u (l++r) (n+m)
  | yes {p : Heads → Bool} {x y s t l n} (h : p (heads s) = true)
      (a : Exec x s t l n) : Exec (.branch p x y) s t l (1+n)
  | no {p : Heads → Bool} {x y s t l n} (h : p (heads s) = false)
      (a : Exec y s t l n) : Exec (.branch p x y) s t l (1+n)
  | tick {p : Heads → Bool} {x s t u l r n m} (h : p (heads s) = true)
      (a : Exec x s t l n) (b : Exec (.loop p x) t u r m) :
      Exec (.loop p x) s u (l++r) (1+n+m)
  | done {p : Heads → Bool} {x s} (h : p (heads s) = false) :
      Exec (.loop p x) s s [] 1
  | ask {s : Store} {y : Word} : Exec .exchange s {s with b := y} [(s.b,y)] 0
  | up {x s t l n m} (a : Exec x s t l n) (le : n ≤ m) : Exec x s t l m

abbrev Go (x : Cmd) (s t : Store) (n : ℕ) := Exec x s t [] n

variable {x y : Cmd} {s t u : Store} {n m : ℕ}

theorem Go.thenRun (a : Go x s t n) (b : Go y t u m) :
    Go (x ;;ₜ y) s u (n+m) := Exec.seq a b

theorem Go.again {p : Heads → Bool} (h : p (heads s) = true)
    (a : Go x s t n) (b : Go (.loop p x) t u m) :
    Go (.loop p x) s u (3+(n+m)) :=
  (Exec.tick h a b).up (by omega)

def nop := Cmd.act fun _ => ⟨.keep,.keep,.keep,.keep⟩
def pop := Cmd.act fun _ => ⟨.take,.keep,.keep,.keep⟩
def push (x : Bool) := Cmd.act fun _ => ⟨.put x,.keep,.keep,.keep⟩
def test (h : Heads) := h.a.getD false
def literal : Word → Cmd
  | [] => nop
  | v::t => literal t ;;ₜ push v

theorem Go.idle (s : Store) : Go nop s s 2 := .act
theorem Go.pushBit (s : Store) (v : Bool) : Go (push v) s {s with a := v::s.a} 2 := .act
theorem Go.popBit (v : Bool) (t : Word) : Go pop (fresh (v::t)) (fresh t) 2 := .act
theorem Go.literal (y x : Word) :
    Go (Binary.literal y) (fresh x) (fresh (y++x)) (2*y.length+2) := by
  induction y with
  | nil => exact Go.idle _
  | cons h t ih =>
    rw [List.length_cons,Nat.mul_succ,show 2*t.length+2+2=2*t.length+2+2 from rfl]
    exact ih.thenRun (Go.pushBit _ h)

end FixedPoint.Binary
