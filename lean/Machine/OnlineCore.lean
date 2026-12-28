import Machine.TMDispatch

/-! A bounded loop language for the two interactive controllers. The heap
is an append-only association list. All registers have up to three
integer subscripts. A call freezes the continuation until a single packet
has been received. There is no instruction for running host code. -/
namespace FixedPoint.Online
open Tariff

structure Key where
  name : String
  i : ℕ := 0
  j : ℕ := 0
  k : ℕ := 0
  deriving BEq, Repr

abbrev Heap := List (Key × ℚ)

def fetch (a : Key) : Heap → ℚ
  | [] => 0
  | (p,z)::s => if a == p then z else fetch a s

structure Mem where
  heap : Heap
  reply : List ℚ

inductive E where
  | lit (n : ℕ)
  | get (key : String) (i j k : E)
  | reply (i : E)
  | op (o : Bin) (x y : E)
  | round (up : Bool) (x : E)

instance (n : ℕ) : OfNat E n := ⟨.lit n⟩
instance : Add E := ⟨.op .add⟩
instance : Sub E := ⟨.op .sub⟩
instance : Mul E := ⟨.op .mul⟩
instance : Div E := ⟨.op .div⟩
instance : Neg E := ⟨fun x => .op .sub 0 x⟩
def r (s : String) := E.get s 0 0 0
def at₁ (s : String) (i : E) := E.get ("1/"++s) i 0 0
def at₂ (s : String) (i j : E) := E.get ("2/"++s) i j 0
def at₃ (s : String) (i j k : E) := E.get ("3/"++s) i j k
def ans := E.reply
def floorE := E.round false
def ceilE := E.round true
def eq := E.op .eq
def le := E.op .le
def lt := E.op .lt
def both := E.op .and
def either := E.op .or
def hi := E.op .max
def lo := E.op .min
def mag (x : E) := hi x (-x)
def clip (x : E) := hi 0 (lo 1 x)

def val (m : Mem) : E → ℚ
  | .lit n => n
  | .get a i j k => fetch ⟨a,⌊val m i⌋₊,⌊val m j⌋₊,⌊val m k⌋₊⟩ m.heap
  | .reply i => m.reply[⌊val m i⌋₊]?.getD 0
  | .op o x y => TM.opQ o (val m x) (val m y)
  | .round b x => TM.roundQ b (val m x)

def nodes : E → ℕ
  | .lit n => n+1
  | .get _ i j k => nodes i + nodes j + nodes k + 5
  | .reply i => nodes i + 2
  | .op _ x y => nodes x + nodes y + 1
  | .round _ x => nodes x + 1

inductive Port where
  | map | basic | coarseOpen | fineOpen | coarseRow | fineRow
  deriving BEq, Repr

inductive C where
  | skip
  | put (s : String) (i j k v : E)
  | seq (a b : C)
  | cond (test : E) (yes no : C)
  | loop (counter : String) (bound test : E) (body : C)
  | call (p : Port) (len : E)
  | guard (test : E)
  | finish (len : E)

def block (xs : List C) := xs.foldr C.seq .skip
def set (s : String) (v : E) := C.put s 0 0 0 v
def put (s : String) (i v : E) := C.put ("1/"++s) i 0 0 v
def put₂ (s : String) (i j v : E) := C.put ("2/"++s) i j 0 v
def put₃ (s : String) := C.put ("3/"++s)
def send (i v : E) := put "wire" i v
def onlyIf (t : E) (body : C) := C.cond t body .skip
def times (s : String) (n : E) (body : C) := C.loop s n 1 body
def inc (s : String) (x : E) := set s (r s + x)

inductive Frame where
  | exec (a : C)
  | iter (name : String) (i rem : ℕ) (test : E) (body : C)

structure State where
  todo : List Frame
  mem : Mem

def push (m : Mem) (a : Key) (v : ℚ) : Mem := ⟨(a,v)::m.heap,m.reply⟩

structure Request where
  port : Port
  data : List ℚ
  deriving Repr, BEq

inductive Event where
  | next (s : State)
  | ask (q : Request) (s : State)
  | result (x : List ℚ)
  | error

def data (m : Mem) (n : ℕ) := (List.range n).map fun i => fetch ⟨"1/wire",i,0,0⟩ m.heap

/-- Numeric guards only reject. There is no saturation or rounding. -/
def bitsOK (W : ℕ) (q : ℚ) : Bool :=
  decide (q.num.natAbs.log2 ≤ W ∧ q.den.log2 ≤ W)

def dispatch (K W : ℕ) (m : Mem) (tail : List Frame) : Frame → Event
  | .exec .skip => .next ⟨tail,m⟩
  | .exec (.seq a b) => .next ⟨.exec a :: .exec b :: tail,m⟩
  | .exec (.cond t a b) =>
    .next ⟨.exec (if val m t = 1 then a else b) :: tail,m⟩
  | .exec (.put a i j k e) =>
    let x := val m e
    if bitsOK W x then .next ⟨tail,push m ⟨a,⌊val m i⌋₊,⌊val m j⌋₊,⌊val m k⌋₊⟩ x⟩ else .error
  | .exec (.guard e) => if val m e = 1 then .next ⟨tail,m⟩ else .error
  | .exec (.loop a e g b) =>
    let n := ⌊val m e⌋₊
    if n ≤ K then .next ⟨.iter a 0 n g b :: tail,m⟩ else .error
  | .iter _ _ 0 _ _ => .next ⟨tail,m⟩
  | .iter a i (n+1) g b =>
    let u := push m ⟨a,0,0,0⟩ i
    if val u g = 1 then .next ⟨.exec b :: .iter a (i+1) n g b :: tail,u⟩ else .next ⟨tail,m⟩
  | .exec (.call p e) =>
    let n := ⌊val m e⌋₊
    if n ≤ K then .ask ⟨p,data m n⟩ ⟨tail,⟨m.heap,[]⟩⟩ else .error
  | .exec (.finish e) =>
    let n := ⌊val m e⌋₊
    if n ≤ K then .result (data m n) else .error

def step (K W : ℕ) (s : State) : Event :=
  match s.todo with
  | [] => .error
  | f::fs => dispatch K W s.mem fs f

def respond (K W : ℕ) (s : State) (packet : List ℚ) : Option State :=
  if packet.length ≤ K ∧ packet.all (bitsOK W) then some ⟨s.todo,⟨s.mem.heap,packet⟩⟩
  else none

def boot (K : ℕ) (code : C) (d : ℕ) (p eps : ℚ) (snap : Bool) : State :=
  ⟨[.exec code],⟨[(⟨"limit",0,0,0⟩,K),(⟨"d",0,0,0⟩,d),(⟨"p",0,0,0⟩,p),(⟨"eps",0,0,0⟩,eps),
    (⟨"snap",0,0,0⟩,if snap then 1 else 0)],[]⟩⟩

end FixedPoint.Online
