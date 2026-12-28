import Machine.MTControl

namespace FixedPoint.Binary


/-- A binary tape, with the head at relative position zero.
The third symbol is a blank. -/
abbrev Tape := ℤ → Option Bool
abbrev Tapes := Four Tape
def showTape (x : Word) (j : ℤ) : Option Bool :=
  if 0 ≤ j then x[j.toNat]? else none
def image (s : Store) : Tapes := ⟨showTape s.a,showTape s.b,showTape s.c,showTape s.d⟩
def read (s : Tapes) : Heads := ⟨s.a 0,s.b 0,s.c 0,s.d 0⟩

theorem read_image (s : Store) : read (image s) = heads s := by
  simp [read,image,heads,showTape,List.head?_eq_getElem?]

inductive Dir
  | left | stay | right
  deriving DecidableEq, Fintype

def delta : Dir → ℤ
  | .left => -1
  | .stay => 0
  | .right => 1

abbrev Shift := Option Bool × Dir
def move (u : Shift) (x : Tape) : Tape := fun i =>
  let j := i+delta u.2
  if j=0 then u.1 else x j
def moveAll (u : Four Shift) (x : Tapes) : Tapes :=
  ⟨move u.a x.a,move u.b x.b,move u.c x.c,move u.d x.d⟩

def first : Edit → Option Bool → Shift
  | .keep,b => (b,.stay)
  | .put _,b => (b,.left)
  | .take,_ => (none,.right)
def second : Edit → Option Bool → Shift
  | .put b,_ => (some b,.stay)
  | _,b => (b,.stay)
def phase (f : Edit → Option Bool → Shift) (u : Four Edit) (x : Heads) : Four Shift :=
  ⟨f u.a x.a,f u.b x.b,f u.c x.c,f u.d x.d⟩

theorem stationary (x : Tape) : move (x 0,.stay) x = x := by
  funext i
  simp only [move,delta,add_zero]
  split
  · subst i;rfl
  rfl

def rest (h : Heads) : Four Shift :=
  ⟨(h.a,.stay),(h.b,.stay),(h.c,.stay),(h.d,.stay)⟩

theorem rest_move (x : Tapes) : moveAll (rest (read x)) x = x := by
  simp [moveAll,rest,read,stationary]

theorem edit_move (x : Word) (u : Edit) :
    let a := showTape x
    let b := move (first u (a 0)) a
    move (second u (b 0)) b = showTape (edit u x) := by
  cases u with
  | keep => simp [edit,second,first,stationary]
  | take =>
    dsimp only [first,second,edit]
    rw [stationary]
    funext i
    by_cases hi : i < 0
    · rcases (show i+1 ≤ 0 by omega).eq_or_lt with h|h
      · simp [move,delta,h,show ¬0 ≤ i by omega,showTape]
      simp [move,delta,h.ne,showTape,h.not_ge,hi.not_ge]
    simp [move,delta,showTape,show i+1 ≠ 0 by omega,show 0 ≤ i+1 by omega,
      show 0 ≤ i by omega,List.getElem?_tail,show (i+1).toNat = i.toNat+1 by omega]
  | put b =>
    funext i
    by_cases hi : i < 0
    · simp [move,first,second,delta,showTape,hi.ne,hi.not_ge,
        show i + -1 ≠ 0 by omega,show ¬0 ≤ i + -1 by omega]
    by_cases e : i = 0
    · subst i;simp [move,second,edit,delta,showTape]
    have w : (i:ℤ).toNat = (i + -1).toNat+1 := by omega
    simp only [move,first,second,edit,delta,add_zero,if_neg e,showTape,
      if_pos (show 0 ≤ i by omega),w,List.getElem?_cons_succ]
    split
    · next eq => rw [eq];simp
    simp [show 0 ≤ i + -1 by omega]

theorem edit_all (s : Store) (f : Heads → Four Edit) :
    let u := f (read (image s))
    let t := moveAll (phase first u (read (image s))) (image s)
    moveAll (phase second u (read t)) t = image (update f s) := by
  dsimp only
  rw [read_image]
  have h (x : Word) : (showTape x) 0 = x.head? := by simp [showTape,List.head?_eq_getElem?]
  simp only [moveAll,phase,read,update,image,heads]
  congr 1 <;> simp only [← h] <;> exact edit_move _ _

end FixedPoint.Binary
