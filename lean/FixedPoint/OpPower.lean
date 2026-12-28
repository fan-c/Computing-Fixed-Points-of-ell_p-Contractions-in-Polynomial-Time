import FixedPoint.OpFinite

noncomputable section
open Finset
namespace FixedPoint.Tariff.Finite

open Can RatGame
variable {b : Size} {R : Ports} {x r : ℝ} {m : ℕ}

def coefficient (a : Can b R 5 r) {n : ℕ} (h : n ≤ b.H) :
    Can b R 11 (Taylor.b r (-1) n) := by
  have recB (i : ℕ) (hi : i ≤ n) :
      Steps b R (Taylor.b r (-1) i) (b.H^1+i*(b.H^9+1)) := by
    induction i with
    | zero => simpa [Taylor.b,Can] using (one (b:=b) (R:=R)).up (l:=1) (by decide)
    | succ i ih =>
      have t := nat (b:=b) (R:=R) i (by omega)
      have v : Can b R 7 ((r-i)*(-1)) := (a.sub t).mul one.neg
      have w : Can b R 3 ((i:ℝ)+1) := t.add one
      rw [Taylor.b,Nat.succ_mul]
      apply Steps.pad (.binary .div (.binary .mul v (ih (by omega))) w)
      have g : b.H^7 + b.H^3 + 1 ≤ b.H^8 := b.join 7 3
      have e : 64*b.H^8 ≤ b.H^9 := b.pad 8
      have := pow_pos b.pos 8
      omega
  exact Steps.pad (recB n le_rfl) (scan_bound b h 9 1)

def polynomial (a : Can b R 5 r) (v : Can b R 55 x) (h : m+7 ≤ b.H) :
    Can b R 59 (Taylor.P r (-1) (m+6) x) := by
  unfold Taylor.P
  apply Can.sum (k:=57) (by rwa [card_range])
  intro i hi
  have z : i ≤ b.H := (mem_range.mp hi).le.trans h
  exact (coefficient a z).mul (v.power z)

/-- Depth is charged linearly. A node of the low branch uses the
previous partial result once. No exponential expansion of the recursion. -/
def frac (a : Can b R 5 r) (v : Can b R 52 x) (h : m+7 ≤ b.H) :
    Can b R 63 (fraction r m m x) := by
  let t := fun i : ℕ => 2^i*x
  have y (i : ℕ) (hi : i ≤ m) : Can b R 53 (t i) :=
    (two.power (n:=i) (by omega)).mul v
  have loop (k i : ℕ) (e : k+i=m) :
      Steps b R (fraction r m k (t i)) (b.H^53+k*(b.H^61+1)) := by
    induction k generalizing i with
    | zero => simpa [fraction] using y i (by omega)
    | succ k ih =>
      have g := y i (by omega)
      have c : Can b R 54 (flag (1/2 ≤ t i)) := half.le g
      rw [fraction,Nat.succ_mul]
      refine Steps.pad (Steps.branch (n:=b.H^53+k*(b.H^61+1)+b.H^59+4) c ?_ ?_) ?_
      · intro j
        rw [if_pos j]
        exact Steps.pad (polynomial a ((one.sub g).up (by decide)) h) (by omega)
      · intro j
        rw [if_neg j,show 2*t i = t (i+1) by unfold t;rw [pow_succ'];ring]
        exact Steps.pad (.binary .mul (polynomial a (half.up (by decide)) h)
          (ih (i+1) (by omega))) (by omega)
      · have z : b.H^54+b.H^59+1 ≤ b.H^60 := b.join 54 59
        have t' : 64*b.H^60 ≤ b.H^61 := b.pad 60
        have := pow_pos b.pos 60
        omega
  have z := loop m 0 (by omega)
  simp only [t,pow_zero,one_mul] at z
  exact Steps.pad z (scan_bound b (by omega : m ≤ b.H) 61 53)

def powerEval (a : Can b R 2 r) (v : Can b R 52 x)
    (h : m+7 ≤ b.H) (n : ⌊r⌋₊ ≤ b.H) :
    Can b R 65 (pw r m x) := by
  have z := a.floor (n.trans b.pow)
  exact (a.eq z).test (v.raised z n)
    ((v.raised z n).mul (frac ((a.sub z).up (by decide)) v h))

end FixedPoint.Tariff.Finite
