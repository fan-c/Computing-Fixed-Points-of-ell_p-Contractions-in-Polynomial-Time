import Machine.MTTape

namespace FixedPoint.Binary


inductive Action
  | move (u : Four Shift)
  | wire
  deriving Fintype

/-- A table on a finite set of states and four scanned symbols. -/
structure Machine where
  Q : Type
  [finite : Fintype Q]
  start : Q
  step : Q → Heads → Action × Option Q

attribute [instance] Machine.finite

/-- Port exchange is the sole special transition. All other transitions
read four symbols, write four symbols and move at most one cell per tape. -/
inductive Effect : Action → Tapes → Tapes → Log → ℕ → Prop
  | localStep {u t} : Effect (.move u) t (moveAll u t) [] 1
  | port {t : Tapes} {x y : Word} (h : t.b = showTape x) :
      Effect .wire t {t with b := showTape y} [(x,y)] 0

inductive Path (M : Machine) :
    Option M.Q → Tapes → Option M.Q → Tapes → Log → ℕ → Prop
  | done {q s} : Path M q s q s [] 0
  | more {q s w p r t z j k n m} (code : M.step q (read s) = (w,p))
      (act : Effect w s t j n) (rest : Path M p t r z k m) :
      Path M (some q) s r z (j++k) (n+m)
  | up {p s q t j n m} (f : Path M p s q t j n) (e : n ≤ m) :
      Path M p s q t j m

variable {M N : Machine} {p q r : Option M.Q} {s t z : Tapes} {j k : Log} {m n : ℕ}

theorem Path.join (f : Path M p s q t j n) (g : Path M q t r z k m) :
    Path M p s r z (j++k) (n+m) := by
  induction f with
  | done => simpa using g
  | more code act _ ih =>
    rw [List.append_assoc,Nat.add_assoc]
    exact .more code act (ih g)
  | up _ le ih => exact (ih g).up (Nat.add_le_add_right le _)

def extend {α β : Type} (f : α → β) (last : Option β) : Option α → Option β
  | some x => some (f x)
  | none => last

def Plug (M N : Machine) (f : M.Q → N.Q) (last : Option N.Q) :=
  ∀ q h, N.step (f q) h = Prod.map id (extend f last) (M.step q h)

theorem Path.embed (g : Path M p s q t j n) {f : M.Q → N.Q} {last : Option N.Q}
    (e : Plug M N f last) :
    Path N (extend f last p) s (extend f last q) t j n := by
  induction g with
  | done => exact .done
  | more code act _ ih => exact .more (by rw [e,code];rfl) act ih
  | up _ le ih => exact ih.up le

def Runs (M : Machine) (s t : Store) (l : Log) (n : ℕ) :=
  Path M (some M.start) (image s) none (image t) l n

theorem Effect.rest (s : Tapes) : Effect (.move (rest (read s))) s s [] 1 :=
  by simpa only [rest_move] using (show Effect (.move (Binary.rest (read s))) s
    (moveAll (Binary.rest (read s)) s) [] 1 from .localStep)

end FixedPoint.Binary
