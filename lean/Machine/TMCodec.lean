import Machine.TMDispatch

/-! Program format. Five opcode bits, three unsigned fields and the
ordered list of bit offsets used by a service call. -/
namespace FixedPoint.TM

structure Header where
  code : ℕ
  a : ℕ
  b : ℕ
  args : List ℕ

def header : Op → Header
  | .load i => ⟨0,i,0,[]⟩
  | .lit i => ⟨1,i,0,[]⟩
  | .bin .add => ⟨2,0,0,[]⟩
  | .bin .sub => ⟨3,0,0,[]⟩
  | .bin .mul => ⟨4,0,0,[]⟩
  | .bin .div => ⟨5,0,0,[]⟩
  | .bin .max => ⟨6,0,0,[]⟩
  | .bin .min => ⟨7,0,0,[]⟩
  | .bin .le => ⟨8,0,0,[]⟩
  | .bin .lt => ⟨9,0,0,[]⟩
  | .bin .eq => ⟨10,0,0,[]⟩
  | .bin .and => ⟨11,0,0,[]⟩
  | .bin .or => ⟨12,0,0,[]⟩
  | .check false => ⟨13,0,0,[]⟩
  | .check true => ⟨14,0,0,[]⟩
  | .round false => ⟨15,0,0,[]⟩
  | .round true => ⟨16,0,0,[]⟩
  | .power false i => ⟨17,i,0,[]⟩
  | .power true i => ⟨18,i,0,[]⟩
  | .save => ⟨19,0,0,[]⟩
  | .receive tag args len => ⟨20,tag,len,args⟩

def dispatch : Header → Op
  | ⟨0,i,_,_⟩ => .load i
  | ⟨1,i,_,_⟩ => .lit i
  | ⟨2,_,_,_⟩ => .bin .add
  | ⟨3,_,_,_⟩ => .bin .sub
  | ⟨4,_,_,_⟩ => .bin .mul
  | ⟨5,_,_,_⟩ => .bin .div
  | ⟨6,_,_,_⟩ => .bin .max
  | ⟨7,_,_,_⟩ => .bin .min
  | ⟨8,_,_,_⟩ => .bin .le
  | ⟨9,_,_,_⟩ => .bin .lt
  | ⟨10,_,_,_⟩ => .bin .eq
  | ⟨11,_,_,_⟩ => .bin .and
  | ⟨12,_,_,_⟩ => .bin .or
  | ⟨13,_,_,_⟩ => .check false
  | ⟨14,_,_,_⟩ => .check true
  | ⟨15,_,_,_⟩ => .round false
  | ⟨16,_,_,_⟩ => .round true
  | ⟨17,i,_,_⟩ => .power false i
  | ⟨18,i,_,_⟩ => .power true i
  | ⟨19,_,_,_⟩ => .save
  | ⟨20,tag,len,args⟩ => .receive tag args len
  | _ => .save

theorem dispatch_header (o : Op) : dispatch (header o) = o ∧ (header o).code < 2^5 := by
  cases o with
  | bin z => cases z <;> exact ⟨rfl,by simp [header]⟩
  | check z | round z | power z _ => cases z <;> exact ⟨rfl,by simp [header]⟩
  | _ => exact ⟨rfl,by simp [header]⟩

def Valid (k : ℕ) (o : Op) :=
  let u := header o
  u.a < 2^k ∧ u.b < 2^k ∧ u.args.length ≤ k ∧ ∀ i ∈ u.args, i ≤ k

def fields (k : ℕ) (l : List ℕ) := l.flatMap (field k)
def fetchMany (k : ℕ) : ℕ → Tape → Option (List ℕ × Tape)
  | 0,s => some ([],s)
  | n+1,s => do
    let (a,t) ← fetch k s
    let (l,u) ← fetchMany k n t
    return (a::l,u)

theorem fetchMany_fields {k : ℕ} {l : List ℕ} (h : ∀ i ∈ l, i ≤ k) (s : Tape) :
    fetchMany k l.length (fields k l ++ s) = some (l,s) := by
  induction l with
  | nil => rfl
  | cons i is ih =>
    have e := (h i (by simp)).trans_lt Nat.lt_two_pow_self
    have m := ih (fun j p => h j (List.mem_cons_of_mem _ p))
    simp [fields] at m
    simp [fields,fetchMany,fetch_field e,m]

@[simp] theorem fields_len (k : ℕ) (l : List ℕ) : (fields k l).length = l.length*k := by
  induction l with
  | nil => simp [fields]
  | cons a t _ => simp [fields,add_mul,add_comm]

def encodeOp (k : ℕ) (o : Op) : Tape :=
  let u := header o
  field 5 u.code ++ field k u.a ++ field k u.b ++ field k u.args.length ++ fields k u.args

def decodeOp (k : ℕ) (s : Tape) : Option (Op × Tape) := do
  let (c,s) ← fetch 5 s
  let (a,s) ← fetch k s
  let (b,s) ← fetch k s
  let (n,s) ← fetch k s
  let (args,t) ← fetchMany k n s
  return (dispatch ⟨c,a,b,args⟩,t)

theorem decodeOp_encode {k : ℕ} {o : Op} (v : Valid k o) (s : Tape) :
    decodeOp k (encodeOp k o ++ s) = some (o,s) := by
  obtain ⟨a,b,n,f⟩ := v
  have g := dispatch_header o
  simp only [encodeOp,decodeOp,List.append_assoc,fetch_field g.2,Option.bind_eq_bind,Option.bind_some,
    fetch_field a,fetch_field b,fetch_field (n.trans_lt Nat.lt_two_pow_self),fetchMany_fields f]
  exact congrArg (fun z => some (z,s)) g.1

theorem op_len {k : ℕ} {o : Op} (v : Valid k o) :
    (encodeOp k o).length ≤ 5+3*k+k*k := by
  have e := Nat.mul_le_mul_right k v.2.2.1
  simp only [encodeOp,List.length_append,field_len,fields_len]
  omega

def program (k : ℕ) (l : List Op) := l.flatMap (encodeOp k)

def packet (k : ℕ) (p : Packet) : Tape :=
  field k p.tag ++ field k p.request.length ++ field k p.answer.length ++ p.request ++ p.answer

def splitBits : ℕ → Tape → Option (Tape × Tape)
  | 0,t => some ([],t)
  | _+1,[] => none
  | n+1,b::t => (splitBits n t).map fun (u,v) => (b::u,v)

theorem split_append (s t : Tape) : splitBits s.length (s++t) = some (s,t) := by
  induction s <;> simp [splitBits, *]

def unpack (k : ℕ) (s : Tape) : Option (Packet × Tape) := do
  let (tag,s) ← fetch k s
  let (n,s) ← fetch k s
  let (m,s) ← fetch k s
  let (rq,s) ← splitBits n s
  let (a,s) ← splitBits m s
  return (⟨tag,rq,a⟩,s)

def Sized (k : ℕ) (p : Packet) := p.tag ≤ k ∧ p.request.length+p.answer.length ≤ k

theorem unpack_packet {k : ℕ} {p : Packet} (h : Sized k p) (s : Tape) :
    unpack k (packet k p ++ s) = some (p,s) := by
  obtain ⟨a,b⟩ := h
  have e : p.request.length < 2^k := (show p.request.length ≤ k by omega).trans_lt Nat.lt_two_pow_self
  have g : p.answer.length < 2^k := (show p.answer.length ≤ k by omega).trans_lt Nat.lt_two_pow_self
  simp [packet,unpack,fetch_field (a.trans_lt Nat.lt_two_pow_self),fetch_field e,fetch_field g,
    split_append]

def unpackList {α : Type} (f : Tape → Option (α × Tape)) : ℕ → Tape → Option (List α)
  | _,[] => some []
  | 0,_::_ => none
  | n+1,b::s => do
    let (x,t) ← f (b::s)
    let l ← unpackList f n t
    return x::l

theorem unpackList_spec {α : Type} {enc : α → Tape} {f : Tape → Option (α × Tape)}
    {P : α → Prop} (pos : ∀ a, 0 < (enc a).length)
    (roundtrip : ∀ a, P a → ∀ s, f (enc a ++ s) = some (a,s))
    {xs : List α} {n : ℕ} (good : ∀ x ∈ xs, P x) (room : xs.length ≤ n) :
    unpackList f n (xs.flatMap enc) = some xs := by
  induction xs generalizing n with
  | nil => simp [unpackList]
  | cons x xs ih =>
    cases n with
    | zero => simp at room
    | succ n =>
      have a := roundtrip x (good x (by simp)) (xs.flatMap enc)
      have v := ih (fun y h => good y (List.mem_cons_of_mem _ h)) (by simpa using room)
      rw [List.flatMap_cons]
      cases e : enc x with
      | nil => have := pos x;simp [e] at this
      | cons b s =>
        rw [e,List.cons_append] at a
        simp [unpackList,a,v]

end FixedPoint.TM
