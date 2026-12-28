import FixedPoint.OpCounters

noncomputable section
open Finset
namespace FixedPoint.Tariff

/-- Arithmetic tables. Every value in a batch reads the preceding
frame. A charge includes one store per scalar, including copies. -/
inductive Batch (b : Size) (R : Ports) : ℕ → (Ports → Type) → Type 1
  | scalar {n x} (e : Steps b R x n) : Batch b R (n+1) (fun S => x ∈ₚ S)
  | both {n m P Q} (a : Batch b R n P) (c : Batch b R m Q) :
      Batch b R (n+m) (fun S => P S × Q S)
  | many {I : Type} [Fintype I] {n} {P : I → Ports → Type}
      (a : ∀ i, Batch b R n (P i)) :
      Batch b R (Fintype.card I*(n+1)) (fun S => ∀ i, P i S)
  | weaken {n P Q} (a : Batch b R n P) (f : ∀ S, R ⊑ₚ S → P S → Q S) : Batch b R n Q
  | pad {n m P} (a : Batch b R n P) (h : n ≤ m) : Batch b R m P

abbrev Block (b : Size) (R : Ports) (k : ℕ) := Batch b R (b.H^k)

variable {b : Size} {R : Ports} {k l : ℕ} {P Q : Ports → Type}

theorem Size.join (b : Size) (k l : ℕ) :
    b.H^k+b.H^l+1 ≤ b.H^(max k l+1) := by
  have := b.grow (le_max_left k l)
  have := b.grow (le_max_right k l)
  have := b.pad (max k l)
  have := pow_pos b.pos (max k l)
  omega

def Can.save {x : ℝ} (h : Can b R k x) :
    Block b R (k+1) (fun S => x ∈ₚ S) :=
  .pad (.scalar h) (by have := b.pad k;have := pow_pos b.pos k;omega)

def Block.pair (a : Block b R k P) (c : Block b R l Q) :
    Block b R (max k l+1) (fun S => P S × Q S) :=
  .pad (.both a c) (le_trans (Nat.le_succ _) (b.join k l))

def Block.up (a : Block b R k P) (h : k ≤ l) : Block b R l P := .pad a (b.grow h)

def Block.all {I : Type} [Fintype I] {p : I → Ports → Type}
    (h : Fintype.card I ≤ b.H) (a : ∀ i, Block b R k (p i)) :
    Block b R (k+2) (fun S => ∀ i, p i S) := by
  apply Batch.pad (.many a)
  rw [show k+2=k+1+1 from rfl,pow_succ']
  exact Nat.mul_le_mul h (by have := b.pad k;have := pow_pos b.pos k;omega)

/-- The only non-arithmetic steps are specified by a service relation.
Its last three arguments are work outside the primitive, queries, LPs.
A continuation must work for every extension containing the exact
promised table. In particular it cannot demand free intermediate data. -/
abbrev Service := Ports → (Ports → Type) → ℕ → ℕ → ℕ → Type 1

inductive Run (b : Size) (A : Service) :
    Ports → ℕ → ℕ → ℕ → (Ports → Type) → Type 1
  | done {R} {P : Ports → Type} (p : P R) : Run b A R 0 0 0 P
  | inspect {R n q m P} {p : Prop} (test : flag p ∈ₚ R)
      (yes : p → Run b A R n q m P) (no : ¬p → Run b A R n q m P) :
      Run b A R (n+1) q m P
  | table {R k n q m P Q} (h : Batch b R k P)
      (next : ∀ S, R ⊑ₚ S → P S → Run b A S n q m Q) :
      Run b A R (k+n) q m Q
  | call {R k n q m i j P Q} (h : A R P k i j)
      (next : ∀ S, R ⊑ₚ S → P S → Run b A S n q m Q) :
      Run b A R (k+n) (i+q) (j+m) Q
  | reserve {R k q m i j P} (a : Run b A R k q m P) (hq : q ≤ i) (hl : m ≤ j) : Run b A R k i j P
  | pad {R k n q m P} (a : Run b A R k q m P) (h : k ≤ n) : Run b A R n q m P

namespace Run
variable {A : Service} {n m q c d e : ℕ}

def bind (h : Run b A R n q m P)
    (f : ∀ S, R ⊑ₚ S → P S → Run b A S c d e Q) :
    Run b A R (n+c) (q+d) (m+e) Q := by
  induction h with
  | done p => simpa using f _ Widen.id p
  | inspect t _ _ y z =>
    rw [add_right_comm _ 1]
    exact .inspect t (fun h => y h f) (fun h => z h f)
  | table t _ ih =>
    rw [Nat.add_assoc]
    exact .table t fun S u p => ih S u p fun T v => f T (u.trans v)
  | call t _ ih =>
    rw [Nat.add_assoc,Nat.add_assoc,Nat.add_assoc]
    exact .call t fun S u p => ih S u p fun T v => f T (u.trans v)
  | reserve _ a t ih => exact .reserve (ih f) (Nat.add_le_add_right a _) (Nat.add_le_add_right t _)
  | pad _ a ih => exact .pad (ih f) (Nat.add_le_add_right a _)

def build (a : Batch b R n P) : Run b A R n 0 0 P := by
  simpa using Run.table (A:=A) a (Q:=P) fun _ _ p => .done p

def finish (a : Run b A R n q m P) (f : ∀ S, R ⊑ₚ S → P S → Q S) :
    Run b A R n q m Q := by
  simpa using a.bind (Q:=Q) fun S u p => .done (f S u p)

end Run
end FixedPoint.Tariff
