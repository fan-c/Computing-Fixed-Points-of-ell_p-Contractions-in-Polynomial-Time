import FixedPoint.OpBinary

/-! Upper costs for scalar formulas. A frame gives explicitly available
scalars. A computation can load a member, use a small integer, or apply
one of the operations below. There is no free real-valued function call.
Integer loop indices are supplied by the loop, with binary conversion
charged. The operations on indices of finite tables are separate from
the scalar comparisons used to construct or select those indices. -/
noncomputable section
open Finset
namespace FixedPoint.Tariff

structure Size where
  H : ℕ
  ample : 1024 ≤ H

variable {b : Size}

theorem Size.pos (b : Size) : 0 < b.H := by have := b.ample;omega

theorem Size.grow (b : Size) {k l : ℕ} (h : k ≤ l) : b.H^k ≤ b.H^l :=
  Nat.pow_le_pow_right b.pos h

theorem Size.pad (b : Size) (k : ℕ) : 64*b.H^k ≤ b.H^(k+1) := by
  rw [pow_succ']
  apply Nat.mul_le_mul_right
  exact le_trans (by decide : 64 ≤ 1024) b.ample

/-- Each binary scalar instruction takes one step. Division has the total
field convention. One may test its denominator and return zero at an
additional unit cost, included below. -/
inductive Bin where
  | add | sub | mul | div | max | min | le | lt | eq | and | or

def Bin.act : Bin → ℝ → ℝ → ℝ
  | .add => (· + ·)
  | .sub => (· - ·)
  | .mul => (· * ·)
  | .div => (· / ·)
  | .max => Max.max
  | .min => Min.min
  | .le => fun x y => flag (x ≤ y)
  | .lt => fun x y => flag (x < y)
  | .eq => fun x y => flag (x = y)
  | .and => fun x y => flag (x = 1 ∧ y = 1)
  | .or => fun x y => flag (x = 1 ∨ y = 1)

/-- A port is a type of references to this value. References can be
distinct even when the stored reals agree. A read needs a reference. -/
abbrev Ports := ℝ → Type
abbrev Ports.Read (x : ℝ) (R : Ports) := R x
infix:50 " ∈ₚ " => Ports.Read

def Ports.one (x : ℝ) : Ports := fun y => PLift (y = x)
def Ports.pair (x z : ℝ) : Ports := fun y => PLift (y = x) ⊕ PLift (y = z)

def Widen (R S : Ports) := ∀ {x}, R x → S x
infix:50 " ⊑ₚ " => Widen
def Widen.id {R : Ports} : Widen R R := fun v => v
def Widen.trans {R S T : Ports} (f : Widen R S) (g : Widen S T) : Widen R T :=
  fun v => g (f v)

/-- The last index is the number of charged operations. Branches first pay
for the controlling scalar and then pay for the selected continuation.
The loop bound includes the reduction and counter increments. -/
inductive Steps (b : Size) (R : Ports) : ℝ → ℕ → Type 1
  | load {x} (h : x ∈ₚ R) : Steps b R x 0
  | digit (n : ℕ) (h : n ≤ 1024) : Steps b R n 1
  | index (n : ℕ) (h : n ≤ 2^b.H) : Steps b R n (2*b.H+2)
  | binary (op : Bin) {x y n m} (u : Steps b R x n) (v : Steps b R y m) :
      Steps b R (op.act x y) (n+m+4)
  | branch {p : Prop} {t x n} (test : Steps b R (flag p) t)
      (yes : p → Steps b R x n) (no : ¬p → Steps b R x n) : Steps b R x (t+n+1)
  | pad {x n m} (u : Steps b R x n) (h : n ≤ m) : Steps b R x m
  | sum {I : Type} (s : Finset I) (f : I → ℝ) (n)
      (body : ∀ i ∈ s, Steps b R (f i) n) :
      Steps b R (∑ i ∈ s, f i) (s.card*(n+2))
  /-- The additional product budgets repeated operands for the width proof.
  Actual evaluation can share the base. -/
  | power {x n} (a : Steps b R x n) (d : ℕ) :
      Steps b R (x^d) (max (n*d) (n+2*d+1))
  | raised {x n m} {i : ℕ} (a : Steps b R x n) (d : Steps b R (i:ℝ) m) :
      Steps b R (x^i) (max (n*i) (n+m+3*i+1))
  | rounding {x n} (a : Steps b R x n) (up : Bool) (limit : Binary.want up x ≤ 2^b.H) :
      Steps b R (Binary.run up x b.H).val (n+(Binary.run up x b.H).ops)

def Steps.round {R : Ports} {n : ℕ} {x : ℝ} (u : Steps b R x n)
    (up : Bool) (h : Binary.want up x ≤ 2^b.H) :
    Steps b R (Binary.want up x) (n+8*b.H+8) := by
  have v := Steps.rounding u up h
  obtain ⟨a,c⟩ := Binary.run_ok up x b.H h
  rw [a] at v
  exact Steps.pad v (by have := b.ample;omega)

/-- A uniform upper bound. The exponent is an absolute natural constant. -/
def Can (b : Size) (R : Ports) (k : ℕ) (x : ℝ) := Steps b R x (b.H^k)

namespace Can
variable {R : Ports} {k l : ℕ} {x y : ℝ}

def read (h : x ∈ₚ R) : Can b R 0 x := Steps.pad (.load h) (Nat.zero_le _)
def digit (n : ℕ) (h : n ≤ 1024) : Can b R 0 n := by
  unfold Can;rw [pow_zero];exact .digit n h
def zero : Can b R 0 0 := by simpa using (digit (b:=b) (R:=R) 0 (by decide))
def one : Can b R 0 1 := by simpa using (digit (b:=b) (R:=R) 1 (by decide))
def numeral (n : ℕ) [n.AtLeastTwo] (h : n ≤ 1024) :
    Can b R 0 (OfNat.ofNat n : ℝ) := by simpa using (digit (b:=b) (R:=R) n h)

def up (u : Can b R k x) (h : k ≤ l) : Can b R l x := Steps.pad u (b.grow h)

def index (n : ℕ) (h : n ≤ 2^b.H) : Can b R 2 n := by
  have t := b.pad 1
  norm_num at t
  exact Steps.pad (.index n h) (by have := b.pos;omega)

def nat (n : ℕ) (h : n ≤ b.H) : Can b R 2 n :=
  index _ (h.trans (Nat.lt_two_pow_self).le)

def binary (f : Bin) (u : Can b R k x) (v : Can b R l y) :
    Can b R (max k l+1) (f.act x y) := by
  have p : 0 < b.H^(max k l) := pow_pos b.pos _
  have g := b.grow (le_max_left k l)
  have h := b.grow (le_max_right k l)
  exact Steps.pad (.binary f u v) (by have := b.pad (max k l); omega)

def add (u : Can b R k x) (v : Can b R l y) :
    Can b R (max k l+1) (x+y) := binary .add u v

def sub (u : Can b R k x) (v : Can b R l y) :
    Can b R (max k l+1) (x-y) := binary .sub u v

def mul (u : Can b R k x) (v : Can b R l y) :
    Can b R (max k l+1) (x*y) := binary .mul u v

def div (u : Can b R k x) (v : Can b R l y) :
    Can b R (max k l+1) (x/y) := binary .div u v

def maximum (u : Can b R k x) (v : Can b R l y) :
    Can b R (max k l+1) (max x y) := binary .max u v

def minimum (u : Can b R k x) (v : Can b R l y) :
    Can b R (max k l+1) (min x y) := binary .min u v

def le (u : Can b R k x) (v : Can b R l y) :
    Can b R (max k l+1) (flag (x ≤ y)) := binary .le u v

def lt (u : Can b R k x) (v : Can b R l y) :
    Can b R (max k l+1) (flag (x < y)) := binary .lt u v

def eq (u : Can b R k x) (v : Can b R l y) :
    Can b R (max k l+1) (flag (x = y)) := binary .eq u v

def neg (u : Can b R k x) : Can b R (k+1) (-x) := by
  simpa using (zero.sub u)

def abs (u : Can b R k x) : Can b R (k+2) |x| := by
  rw [abs_eq_max_neg]
  simpa using (u.up (Nat.le_succ _)).maximum u.neg

def power (u : Can b R k x) {n : ℕ} (h : n ≤ b.H) :
    Can b R (max k 1+1) (x^n) := by
  have g := b.grow (le_max_left k 1)
  have q := b.grow (le_max_right k 1)
  rw [pow_one] at q
  exact Steps.pad (.power u n) (max_le (by rw [pow_succ];exact Nat.mul_le_mul g h)
    (by have := b.pad (max k 1);have := b.pos;omega))

/-- A calculated integer exponent, supplied by a second scalar program. -/
def raised (a : Can b R k x) {i : ℕ} (e : Can b R l (i:ℝ)) (h : i ≤ b.H) :
    Can b R (max (max k l) 1 + 1) (x^i) := by
  have u := b.grow (le_trans (le_max_left k l) (le_max_left _ 1))
  have v := b.grow (le_trans (le_max_right k l) (le_max_left _ 1))
  have t := b.grow (le_max_right (max k l) 1)
  rw [pow_one] at t
  exact Steps.pad (.raised a e) (max_le (by rw [pow_succ];exact Nat.mul_le_mul u h)
    (by have := b.pad (max (max k l) 1);have := b.pos;omega))

def ceil (u : Can b R k x) (h : ⌈x⌉₊ ≤ 2^b.H) :
    Can b R (max k 1+1) ⌈x⌉₊ := by
  have g := b.grow (le_max_left k 1)
  have q := b.grow (le_max_right k 1)
  rw [pow_one] at q
  exact Steps.pad (.round u true h) (by have := b.pad (max k 1);have := b.pos;omega)

def floor (u : Can b R k x) (h : ⌊x⌋₊ ≤ 2^b.H) :
    Can b R (max k 1+1) ⌊x⌋₊ := by
  have g := b.grow (le_max_left k 1)
  have q := b.grow (le_max_right k 1)
  rw [pow_one] at q
  exact Steps.pad (.round u false h) (by have := b.pad (max k 1);have := b.pos;omega)

def choose {p : Prop} (t : Can b R k (flag p))
    (a : p → Can b R l x) (c : ¬p → Can b R l x) : Can b R (max k l+1) x := by
  have g := b.grow (le_max_left k l)
  have h := b.grow (le_max_right k l)
  have hp := pow_pos b.pos (max k l)
  exact Steps.pad (.branch t a c) (by have := b.pad (max k l);omega)

def test {p : Prop} [Decidable p] {r : ℕ} (t : Can b R k (flag p))
    (a : Can b R l x) (c : Can b R r y) : Can b R (max k (max l r)+1) (if p then x else y) :=
  choose t (fun h => by rw [if_pos h];exact a.up (le_max_left _ _))
    (fun h => by rw [if_neg h];exact c.up (le_max_right _ _))

def conj {p q : Prop} (u : Can b R k (flag p)) (v : Can b R l (flag q)) :
    Can b R (max k l+1) (flag (p ∧ q)) := by
  have h := binary .and u v
  by_cases a : p <;> by_cases d : q <;> simpa [Bin.act,flag,a,d] using h

def disj {p q : Prop} (u : Can b R k (flag p)) (v : Can b R l (flag q)) :
    Can b R (max k l+1) (flag (p ∨ q)) := by
  have h := binary .or u v
  by_cases a : p <;> by_cases d : q <;> simpa [Bin.act,flag,a,d] using h

def sum {I : Type} {s : Finset I} {f : I → ℝ}
    (hc : s.card ≤ b.H) (u : ∀ i ∈ s, Can b R k (f i)) :
    Can b R (k+2) (∑ i ∈ s, f i) := by
  apply Steps.pad (.sum s f _ u)
  apply le_trans (Nat.mul_le_mul_right _ hc)
  rw [show k+2=k+1+1 from rfl,pow_succ' _ (k+1)]
  exact Nat.mul_le_mul_left _ (by have := b.pad k;have := pow_pos b.pos k;omega)

def total {I : Type} [Fintype I] {f : I → ℝ}
    (hc : Fintype.card I ≤ b.H) (u : ∀ i, Can b R k (f i)) :
    Can b R (k+2) (∑ i, f i) := sum (card_univ.trans_le hc) (fun i _ => u i)

end Can
end FixedPoint.Tariff
