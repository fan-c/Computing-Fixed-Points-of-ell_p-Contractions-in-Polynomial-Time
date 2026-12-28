import Machine.TMProgress

/-! Four binary tapes. At instruction boundaries even the operand stack
and reply queue have been serialized. All functions in the interpreter
are executable. The continuation of the instruction tape is shared. -/
namespace FixedPoint.TM

structure Machine where
  code : Tape
  heap : Tape
  stack : Tape
  bus : Tape

def binary (w k : ℕ) (p : List Op) (s : State) : Machine :=
  ⟨program k p,s.heap,s.stack.flatMap (pack w),s.bus.flatMap (packet k)⟩

def live (a : Machine) := a.heap.length + a.stack.length + a.bus.length

def readCost (w : ℕ) : Op → ℕ
  | .load i => i+span w
  | .receive _ is _ => (is.map fun i => i+span w).sum
  | _ => 0

def transfer (w : ℕ) (o : Op) (a b : Machine) :=
  live a + live b + (a.code.length-b.code.length) + readCost w o

structure Result where
  visits : ℕ
  copies : ℕ
  final : Machine

def tick (w k : ℕ) (a : Machine) : Option Result := do
  let (o,p) ← decodeOp k a.code
  let xs ← unpackList (parse w) k a.stack
  let bs ← unpackList (unpack k) k a.bus
  let t ← step w o ⟨a.heap,xs,bs⟩
  let z : Machine := ⟨p,t.heap,t.stack.flatMap (pack w),t.bus.flatMap (packet k)⟩
  return ⟨cost o,transfer w o a z,z⟩

def drive (w k : ℕ) : ℕ → Machine → Option Result
  | 0,a => if a.code.isEmpty then some ⟨0,0,a⟩ else none
  | n+1,a => if a.code.isEmpty then some ⟨0,0,a⟩ else do
    let x ← tick w k a
    let y ← drive w k n x.final
    return ⟨x.visits+y.visits,x.copies+y.copies,y.final⟩

variable {w k n : ℕ} {p : List Op} {o : Op} {s t : State}

theorem empty_run (w k n : ℕ) (s : State) :
    drive w k n (binary w k [] s) = some ⟨0,0,binary w k [] s⟩ := by
  cases n <;> rfl

theorem instruction (v : Valid k o) (u : Safe w k s)
    (pos : 0 < k) (a : s.stack.length ≤ k) (b : s.bus.length ≤ k)
    (e : step w o s = some t) (p : List Op) :
    tick w k (binary w k (o::p) s) = some
      ⟨cost o,transfer w o (binary w k (o::p) s) (binary w k p t),binary w k p t⟩ := by
  have stack := unpackList_spec (enc:=pack w) (f:=parse w)
    (fun q => by simp [span]) (fun _ => parse_pack) u.stack a
  have bus := unpackList_spec (enc:=packet k) (f:=unpack k)
    (fun p => by simp [packet];omega) (fun _ => unpack_packet) u.bus b
  simp [tick,binary,program,decodeOp_encode v,stack,bus,e]

theorem code_nonempty (w k : ℕ) (o : Op) (p : List Op) (s : State) :
    (binary w k (o::p) s).code.isEmpty = false := by
  simp [binary,program,encodeOp,field]

theorem sum_scan {l : List ℕ} (f : ∀ i ∈ l, i ≤ k) :
    (l.map fun i => i+span w).sum ≤ l.length*(k+span w) := by
  induction l with
  | nil => simp
  | cons i is ih =>
    have u := ih (fun j a => f j (List.mem_cons_of_mem _ a))
    have h := f i (by simp)
    rw [List.map_cons,List.sum_cons,List.length_cons,add_mul];omega

theorem read_bound (v : Valid k o) (h : s.heap.length ≤ k) (e : step w o s = some t) : readCost w o ≤ (k+1)*(k+span w) := by
  have z : k+span w ≤ (k+1)*(k+span w) := Nat.le_mul_of_pos_left _ (by omega)
  cases o with
  | receive tag args len =>
    have a : args.length ≤ k := v.2.2.1
    exact (sum_scan (w:=w) (l:=args) v.2.2.2).trans (Nat.mul_le_mul_right _ (by omega))
  | load i =>
    simp only [readCost]
    cases y : read w i s.heap with
    | none => cases s;simp [step,y] at e
    | some q => exact (Nat.add_le_add_right ((read_inside y).trans h) _).trans z
  | _ => simp [readCost]

end FixedPoint.TM
