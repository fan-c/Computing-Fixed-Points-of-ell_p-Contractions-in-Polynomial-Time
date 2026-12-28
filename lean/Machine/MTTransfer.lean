import Machine.MTScan

namespace FixedPoint.Binary


def flipB := Cmd.loop (fun h => h.b.isSome)
  (.act fun h => ⟨.keep,.take,.put (h.b.getD false),.keep⟩)

theorem bToC (x m c : Word) :
    Go flipB ⟨m,x,c,[]⟩ ⟨m,[],x.reverse++c,[]⟩ (3*x.length+1) := by
  induction x generalizing c with
  | nil => exact .done rfl
  | cons h t ih =>
    rw [List.length_cons,List.reverse_cons,List.append_assoc,List.singleton_append,
      show 3*(t.length+1)+1 = 1+2+(3*t.length+1) by omega]
    exact Exec.tick (l:=[]) (r:=[]) (n:=2) rfl .act (ih (h::c))

def prependB := flipB ;;ₜ shiftC false
def takeValue := scan .c ;;ₜ shiftC true
def duplicate := takeValue ;;ₜ prependB
def exchangeTop := scan .b ;;ₜ scan .c ;;ₜ shiftB ;;ₜ shiftC false

theorem prepend (x m : Word) : Go prependB ⟨m,x,[],[]⟩ (fresh (x++m)) (6*x.length+2) := by
  have h := bToC x m []
  rw [List.append_nil] at h
  have k := fromC x.reverse m [] false
  rw [List.length_reverse,List.reverse_reverse] at k
  exact (h.thenRun k).up (by omega)

theorem duplicateToB (x : Tree) (m : Word) :
    Go takeValue (fresh (x.bits++m)) ⟨x.bits++m,x.bits,[],[]⟩ (6*x.size+4) := by
  have h := scanAll .c x m [] []
  simp only [scatter,List.append_nil] at h
  have k := fromC x.bits.reverse m [] true
  rw [List.length_reverse,List.reverse_reverse,if_pos rfl,List.append_nil] at k
  exact (h.thenRun k).up (by unfold Tree.size;omega)

theorem copyTop (x : Tree) (m : Word) :
    Go duplicate (fresh (x.bits++m)) (fresh (x.bits++(x.bits++m))) (12*x.size+6) :=
  ((duplicateToB x m).thenRun (prepend _ _)).up (by unfold Tree.size;omega)

theorem swapTop (x y : Tree) (m : Word) :
    Go exchangeTop (fresh (x.bits++(y.bits++m))) (fresh (y.bits++(x.bits++m)))
      (6*(x.size+y.size)+8) := by
  have f := scanAll .b x (y.bits++m) [] []
  have g := scanAll .c y m x.bits.reverse []
  simp only [scatter,List.append_nil] at f g
  have h := fromB x.bits.reverse m y.bits.reverse
  have i := fromC y.bits.reverse (x.bits++m) [] false
  rw [List.length_reverse,List.reverse_reverse] at h i
  exact (f.thenRun (g.thenRun (h.thenRun i))).up (by unfold Tree.size;omega)

def firstPart := pop ;;ₜ scan .b ;;ₜ scan .none ;;ₜ shiftB
def secondPart := pop ;;ₜ scan .none

theorem getFirst (x y : Tree) (m : Word) :
    Go firstPart (fresh ((x.fork y).bits++m)) (fresh (x.bits++m)) (6*(x.fork y).size+3) := by
  have f := scanAll .b x (y.bits++m) [] []
  have g := scanAll .none y m x.bits.reverse []
  simp only [scatter,List.append_nil] at f g
  have h := fromB x.bits.reverse m []
  rw [List.length_reverse,List.reverse_reverse] at h
  rw [Tree.bits,List.cons_append,List.append_assoc,Tree.fork_size]
  exact ((Go.popBit true _).thenRun (f.thenRun (g.thenRun h))).up (by unfold Tree.size;omega)

theorem getSecond (x y : Tree) (m : Word) :
    Go secondPart (fresh ((x.fork y).bits++m)) (fresh (y.bits++m)) (3*(x.fork y).size+2) := by
  rw [Tree.bits,List.cons_append,List.append_assoc,Tree.fork_size]
  exact ((Go.popBit true _).thenRun (scanAll .none x (y.bits++m) [] [])).up (by omega)

end FixedPoint.Binary
