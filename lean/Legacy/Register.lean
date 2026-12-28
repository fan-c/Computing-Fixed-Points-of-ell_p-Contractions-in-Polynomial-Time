import FixedPoint.DraftRate

/-! First-order real arithmetic. Input leaves are named addresses or
natural literals. There is no constructor embedding an arbitrary real,
a function returning one, an array oracle, or a supplied work estimate.
Branches use a scalar comparison. The padded evaluator charges both
arms, and the interpreter that branches pays only for the arm taken. -/
noncomputable section
open Finset
namespace FixedPoint.Wire

inductive Op where
  | add | sub | mul | div | max | min | pow | abs | log | exp | sqrt

def Op.act : Op → ℝ → ℝ → ℝ
  | .add => (· + ·)
  | .sub => (· - ·)
  | .mul => (· * ·)
  | .div => (· / ·)
  | .max => Max.max
  | .min => Min.min
  | .pow => (· ^ ·)
  | .abs => fun x _ => |x|
  | .log => fun x _ => Real.log x
  | .exp => fun x _ => Real.exp x
  | .sqrt => fun x _ => Real.sqrt x

inductive Code (R : Type) : Type 1 where
  | read (i : R)
  | nat (n : ℕ)
  | calc2 (o : Op) (x y : Code R)
  | test (x y yes no : Code R)
  | loop {I : Type} [Fintype I] (f : I → Code R)

namespace Code
variable {R A : Type} (m : R → ℝ)

def eval : Code R → ℝ
  | read i => m i
  | nat i => i
  | calc2 op x y => op.act (eval x) (eval y)
  | test x y a b => if eval x ≤ eval y then eval a else eval b
  | loop f => ∑ i, eval (f i)

def bill : Code R → ℕ
  | read _ | nat _ => 0
  | calc2 _ x y => bill x + bill y + 1
  | test x y a b => bill x + bill y + 1 + bill a + bill b
  | loop f => ∑ i, (bill (f i) + 1)

def used : Code R → ℕ
  | read _ | nat _ => 0
  | calc2 _ x y => used x + used y + 1
  | test x y a b => used x + used y + 1 + (if eval m x ≤ eval m y then used a else used b)
  | loop f => ∑ i, (used (f i) + 1)

theorem run (z : Code R) : z.used m ≤ z.bill := by
  induction z with
  | read | nat => exact le_rfl
  | calc2 _ x y h k => simp only [used,bill];omega
  | test x y a b hx hy ha hb => simp only [used,bill];split <;> omega
  | loop f ih => exact sum_le_sum fun i _ => Nat.add_le_add (ih i) le_rfl

def rename (f : R → A) : Code R → Code A
  | read i => read (f i)
  | nat i => nat i
  | calc2 op x y => calc2 op (rename f x) (rename f y)
  | test x y a b => test (rename f x) (rename f y) (rename f a) (rename f b)
  | loop g => loop fun i => rename f (g i)

theorem address (f : R → A) (a : A → ℝ) (z : Code R) :
    (z.rename f).eval a = z.eval (fun i => a (f i)) ∧ (z.rename f).bill = z.bill := by
  induction z with
  | read | nat => exact ⟨rfl,rfl⟩
  | calc2 _ x y h k => simp only [rename,eval,bill,h.1,h.2,k.1,k.2,and_self]
  | test x y u v h k l q =>
    simp only [rename,eval,bill,h.1,k.1,l.1,q.1,h.2,k.2,l.2,q.2,and_self]
  | loop g ih =>
    exact ⟨sum_congr rfl (fun i _ => (ih i).1),
      sum_congr rfl (fun i _ => congrArg (· + 1) (ih i).2)⟩

def band (a x b : Code R) := test a x (test x b (nat 1) (nat 0)) (nat 0)
theorem band_eq (a x b : Code R) :
    (band a x b).eval m = flag (a.eval m ≤ x.eval m ∧ x.eval m ≤ b.eval m) := by
  simp only [band,eval,Nat.cast_one,Nat.cast_zero,flag]
  split_ifs <;> simp_all

end Code
open Code

/-- A complete write of a finite table, exposing precisely the output
addresses available to the following stage. Input indices need no
Fintype instance. Table indices do. -/
structure Write (R A : Type) where
  code : A → Code R

namespace Write
variable {R A : Type} (z : Write R A)
def fill (m : R → ℝ) (i : A) := (z.code i).eval m
def charge [Fintype A] := ∑ i, (z.code i).bill
def actual [Fintype A] (m : R → ℝ) := ∑ i, (z.code i).used m
theorem bound [Fintype A] (m : R → ℝ) : z.actual m ≤ z.charge :=
  sum_le_sum fun _ _ => Code.run _ _
theorem count [Fintype A] {k : ℕ} (h : ∀ i, (z.code i).bill ≤ k) :
    z.charge ≤ Fintype.card A*k := by
  simpa using sum_le_sum (s := univ) fun i _ => h i

end Write
end FixedPoint.Wire
