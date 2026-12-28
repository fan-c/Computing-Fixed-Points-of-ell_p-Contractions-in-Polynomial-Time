import FixedPoint.FineGame
import FixedPoint.SignedMemory

/-! Scalar computations with separate values and operation counts.
Reading a register is free. Each binary operation, comparison and
elementary function adds one. A conditional evaluates just one arm. -/
noncomputable section
open Finset
namespace FixedPoint

structure Scalar (α : Type) where
  val : α
  ops : ℕ

namespace Scalar
variable {A B : Type}

def reg (a : A) : Scalar A := ⟨a,0⟩
def bind (a : Scalar A) (f : A → Scalar B) : Scalar B :=
  let b := f a.val
  ⟨b.val,a.ops+b.ops⟩

def add (a b : Scalar ℝ) : Scalar ℝ := ⟨a.val+b.val,a.ops+b.ops+1⟩
def sub (a b : Scalar ℝ) : Scalar ℝ := ⟨a.val-b.val,a.ops+b.ops+1⟩
def mul (a b : Scalar ℝ) : Scalar ℝ := ⟨a.val*b.val,a.ops+b.ops+1⟩
def div (a b : Scalar ℝ) : Scalar ℝ := ⟨a.val/b.val,a.ops+b.ops+1⟩
def exp (a : Scalar ℝ) : Scalar ℝ := ⟨Real.exp a.val,a.ops+1⟩
def pow2 (n : ℕ) : Scalar ℝ := ⟨2^n,1⟩
def abs (a : Scalar ℝ) : Scalar ℝ := ⟨|a.val|,a.ops+1⟩
def clip (a : Scalar ℝ) : Scalar ℝ := ⟨max 0 (min 1 a.val),a.ops+2⟩

def branch (a b : Scalar ℝ) (yes no : Unit → Scalar A) : Scalar A :=
  let c := if a.val ≤ b.val then yes () else no ()
  ⟨c.val,a.ops+b.ops+1+c.ops⟩

def table [Fintype A] (f : A → Scalar B) : Scalar (A → B) :=
  ⟨fun a => (f a).val,∑ a, (f a).ops⟩

def sum (s : Finset A) (f : A → Scalar ℝ) : Scalar ℝ :=
  ⟨∑ a ∈ s, (f a).val,∑ a ∈ s, ((f a).ops+1)⟩

theorem table_ops [Fintype A] {f : A → Scalar B} {k : ℕ} (h : ∀ i, (f i).ops ≤ k) :
    (table f).ops ≤ Fintype.card A*k := by
  simpa only [sum_const,card_univ,smul_eq_mul] using
    sum_le_sum (s := univ) fun i _ => h i

def power (z : ℝ) : ℕ → Scalar ℝ
  | 0 => reg 1
  | k+1 => (power z k).mul (reg z)

theorem power_eq (z : ℝ) (k : ℕ) : power z k = ⟨z^k,k⟩ := by
  induction k with
  | zero => simp [power,reg]
  | succ k ih => simp [power,ih,pow_succ,mul,reg]

def term (q : Block) (z : ℝ) (k : ℕ) :=
  (power z (k+1)).bind fun t =>
    ((reg (q.plus k)).mul ((reg 1).add (reg t))).add
      ((reg (q.minus k)).mul ((reg 1).sub (reg t)))

def poly (q : Block) (S : ℕ) (z : ℝ) :=
  (reg q.base).add (sum (range S) (term q z))

theorem poly_eq (q : Block) (S : ℕ) (z : ℝ) : (poly q S z).val = q.eval S z := by
  simp only [poly,reg,add,sum,term,power_eq,bind,sub,mul,Block.eval]

def polyOps (S : ℕ) := S*(S+7)+1

theorem poly_ops (q : Block) (S : ℕ) (z : ℝ) : (poly q S z).ops ≤ polyOps S := by
  have h : ∀ k ∈ range S, (term q z k).ops+1 ≤ S+7 := by
    intro k hk
    simp only [term,power_eq,bind,mul,add,sub,reg]
    have := mem_range.mp hk
    omega
  have hs := sum_le_sum h
  rw [sum_const,card_range,smul_eq_mul] at hs
  unfold poly polyOps
  simpa only [add,reg,sum,zero_add] using Nat.add_le_add_right hs 1

def middle (x y : ℝ) := ((reg x).add (reg y)).div (reg 2)

def root (q : Block) (S : ℕ) : (a b : ℝ) → ℕ → Scalar ℝ
  | a,b,0 => middle a b
  | a,b,n+1 => (middle a b).bind fun c =>
    branch (reg 0) (poly q S c) (fun _ => root q S c b n) (fun _ => root q S a c n)

theorem root_eq (q : Block) (S n : ℕ) (a b : ℝ) :
    (root q S a b n).val = bisect (q.eval S) a b n := by
  induction n generalizing a b with
  | zero => rw [root,bisect];rfl
  | succ n ih =>
    rw [root,bisect]
    simp only [bind,branch,middle,div,add,reg,poly_eq]
    split <;> exact ih _ _

theorem root_ops (q : Block) (S n : ℕ) (a b : ℝ) :
    (root q S a b n).ops ≤ 2 + n*(polyOps S+3) := by
  induction n generalizing a b with
  | zero => simp [root,middle,div,add,reg]
  | succ n ih =>
    rw [root,Nat.succ_mul]
    simp only [bind,middle,div,add,reg,branch]
    have := poly_ops q S ((a+b)/2)
    split
    · have h := ih ((a+b)/2) b
      omega
    · have h := ih a ((a+b)/2)
      omega

def search (q : Block) (S n : ℕ) :=
  branch (poly q S (-1)) (reg 0) (fun _ => reg (-1))
    (fun _ => branch (reg 0) (poly q S 1) (fun _ => reg 1) (fun _ => root q S (-1) 1 n))

theorem search_eq (q : Block) (S n : ℕ) : (search q S n).val = pick q S n := by
  simp only [search,branch,poly_eq,reg,pick]
  split
  · rfl
  · split
    · rfl
    · exact root_eq q S n _ _

theorem search_ops (q : Block) (S n : ℕ) :
    (search q S n).ops + 2 ≤ 64*(n+1)*(S+1)^2 := by
  have h : (search q S n).ops ≤ 2*(polyOps S+1)+2+n*(polyOps S+3) := by
    have a := poly_ops q S (-1)
    have b := poly_ops q S 1
    have c := root_ops q S n (-1) 1
    simp only [search,branch,reg]
    split_ifs <;> simp only <;> omega
  have e : polyOps S+3 ≤ 16*(S+1)^2 := by
    unfold polyOps
    nlinarith
  have d := Nat.mul_le_mul_left n e
  nlinarith [Nat.zero_le ((S+1)^2)]

variable {J E A : Type} [Fintype J] [Fintype E] [Fintype A]
  {P : Problem J} {a : Atoms J A} {w : J → Law A} {g : Grid P a w E}

def point (d : Region g) (n : ℕ) (q : FineGuess J) :=
  table fun j => (reg (d.fine j).c).add ((reg (d.fine j).h).mul (search (q j).val g.S n))

omit [Fintype E] in
theorem point_eq (d : Region g) (n : ℕ) (q : FineGuess J) :
    (point d n q).val = d.query n q := by
  funext j
  simp only [point,table,reg,add,mul,search_eq,Region.query]

omit [Fintype E] in
theorem point_ops (d : Region g) (n : ℕ) (q : FineGuess J) :
    (point d n q).ops ≤ Fintype.card J * (64*(n+1)*(g.S+1)^2) := by
  apply table_ops
  intro j
  simp only [add,mul,reg,zero_add]
  exact search_ops (q j).val g.S n

end Scalar
end FixedPoint
