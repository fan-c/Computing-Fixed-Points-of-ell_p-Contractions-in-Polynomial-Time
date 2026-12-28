import Machine.TMWords

/-! A closed instruction set. Neither programs nor service records
contain functions. Flags and variable exponents are checked on use.
The head of the operand stack is the most recently computed word. -/
namespace FixedPoint.TM
open Bits Tariff

def opQ : Bin → ℚ → ℚ → ℚ
  | .add => (· + ·)
  | .sub => (· - ·)
  | .mul => (· * ·)
  | .div => (· / ·)
  | .max => Max.max
  | .min => Min.min
  | .le => fun x y => if x ≤ y then 1 else 0
  | .lt => fun x y => if x < y then 1 else 0
  | .eq => fun x y => if x = y then 1 else 0
  | .and => fun x y => if x = 1 ∧ y = 1 then 1 else 0
  | .or => fun x y => if x = 1 ∨ y = 1 then 1 else 0

theorem opQ_cast (o : Bin) (a b : ℚ) : (opQ o a b : ℝ) = o.act a b := by
  have t (q : ℚ) : (q:ℝ) = 1 ↔ q = 1 := by norm_cast
  cases o <;> simp [opQ,Bin.act,flag,Rat.cast_max,Rat.cast_min,t,apply_ite Rat.cast]

def roundQ (u : Bool) (q : ℚ) : ℕ := if u then ⌈q⌉₊ else ⌊q⌋₊

theorem roundQ_cast (u : Bool) (a : ℚ) : roundQ u a = Binary.want u a := by
  cases u
  · change ⌊a⌋₊ = ⌊(a:ℝ)⌋₊
    apply le_antisymm
    · by_cases h : ⌊a⌋₊ = 0
      · omega
      rw [Nat.le_floor_iff' h];exact_mod_cast (Nat.le_floor_iff' h).mp le_rfl
    · by_cases h : ⌊(a:ℝ)⌋₊ = 0
      · omega
      rw [Nat.le_floor_iff' h];exact_mod_cast (Nat.le_floor_iff' h).mp le_rfl
  · change ⌈a⌉₊ = ⌈(a:ℝ)⌉₊
    apply le_antisymm <;> rw [Nat.ceil_le]
    · exact_mod_cast Nat.le_ceil (a:ℝ)
    · exact_mod_cast Nat.le_ceil a

def rep (w : ℕ) (a : ℚ) : ℕ → Option ℚ
  | 0 => some 1
  | i+1 => do
    let t ← rep w a i
    if widthOK w (t*a) then some (t*a) else none

theorem rep_spec {w d : ℕ} {a : ℚ} (h : ∀ i ≤ d, widthOK w (a^i)) :
    rep w a d = some (a^d) := by
  induction d with
  | zero => simp [rep]
  | succ d ih =>
    have p := h (d+1) le_rfl
    rw [pow_succ] at p
    simp [rep,ih (fun i hi => h i (by omega)),p,pow_succ]

inductive Op
  | load (atBit : ℕ)
  | lit (n : ℕ)
  | bin (o : Bin)
  | check (yes : Bool)
  | round (up : Bool)
  | power (dynamic : Bool) (d : ℕ)
  | save
  | receive (tag : ℕ) (args : List ℕ) (bits : ℕ)

def cost : Op → ℕ
  | .power _ d => d+1
  | _ => 1

def work (p : List Op) := (p.map cost).sum

@[simp] theorem work_cons (o : Op) (p : List Op) :
    work (o::p) = cost o + work p := by simp [work]
@[simp] theorem work_nil : work [] = 0 := rfl
@[simp] theorem work_app (p q : List Op) :
    work (p++q) = work p + work q := by simp [work]

structure Packet where
  tag : ℕ
  request : Tape
  answer : Tape

def gather (w : ℕ) (h : Tape) : List ℕ → Option Tape
  | [] => some []
  | i::is => do
    let q ← read w i h
    let t ← gather w h is
    return pack w q ++ t

structure State where
  heap : Tape
  stack : List ℚ
  bus : List Packet

def push (w : ℕ) (h : Tape) (s : List ℚ) (b : List Packet) (q : ℚ) :=
  if widthOK w q then some (State.mk h (q::s) b) else none

def step (w : ℕ) : Op → State → Option State
  | .load i, ⟨h,s,b⟩ => do push w h s b (← read w i h)
  | .lit n, ⟨h,s,b⟩ => push w h s b n
  | .bin o, ⟨h,y::x::s,b⟩ => push w h s b (opQ o x y)
  | .check yes, ⟨h,x::s,b⟩ =>
    if x = (if yes then 1 else 0) then some ⟨h,s,b⟩ else none
  | .round u, ⟨h,x::s,b⟩ => push w h s b (roundQ u x)
  | .power false d, ⟨h,x::s,b⟩ => do push w h s b (← rep w x d)
  | .power true d, ⟨h,y::x::s,b⟩ =>
    if y = d then do push w h s b (← rep w x d) else none
  | .save, ⟨h,x::s,b⟩ => some ⟨h ++ pack w x,s,b⟩
  | .receive tag args len, ⟨h,s,f::b⟩ => do
    let req ← gather w h args
    if f.tag = tag ∧ f.request = req ∧ f.answer.length = len then
      some ⟨h ++ f.answer,s,b⟩ else none
  | _, _ => none

def run (w : ℕ) : List Op → State → Option State
  | [], v => some v
  | o::p, v => (step w o v).bind (run w p)

theorem run_app (w : ℕ) (p q : List Op) (v : State) :
    run w (p++q) v = (run w p v).bind (run w q) := by
  induction p generalizing v with
  | nil => rfl
  | cons o p ih =>
    simp only [List.cons_append,run]
    cases step w o v <;> simp [ih]

end FixedPoint.TM
