import FixedPoint.OpAxis

noncomputable section
open Finset
namespace FixedPoint.Tariff.Can

variable {b : Size} {R : Ports} {k l : ℕ} {x q : ℝ}

/-- Pay for testing consecutive integers starting at zero, stopping at
the first successful comparison. The stop index need not be input. -/
def stopAt {n : ℕ} (h : n+1 ≤ b.H)
    (f : ℕ → Prop) (ok : ∀ i, f i ↔ n ≤ i)
    (u : ∀ i, i ≤ n → Can b R k (flag (f i))) :
    Can b R (max k 2+2) (n:ℝ) := by
  let rec loop (i : ℕ) (hi : i ≤ n) :
      Steps b R (n:ℝ) (b.H^2+(n-i+1)*(b.H^k+1)) := by
    rw [Nat.succ_mul]
    refine Steps.pad (.branch (u i hi) (n:=b.H^2+(n-i)*(b.H^k+1)) ?_ ?_) (by omega)
    · intro hp
      have e := le_antisymm hi ((ok i).mp hp)
      exact Steps.pad (e ▸ (Can.nat (b:=b) (R:=R) i (by omega))) (by omega)
    · intro hp
      have t : i+1 ≤ n := Nat.lt_of_not_ge (fun g => hp ((ok i).mpr g))
      exact Steps.pad (loop (i+1) t) (by rw [show n-(i+1)+1 = n-i by omega])
  termination_by n-i
  exact Steps.pad (loop 0 (Nat.zero_le _)) (by simpa using scan_bound b h k 2)

def logceil (a : Can b R k x) (r : Can b R l q) (hx : 0 < x) (hq : 1 < q)
    (h : ⌈Real.logb q x⌉₊+1 ≤ b.H) :
    Can b R (max (max k (max l 1+1)+1) 2+2) (⌈Real.logb q x⌉₊:ℝ) := by
  refine stopAt h (fun i => x ≤ q^i) (fun i => ?_)
    (fun i hi => a.le (r.power (n:=i) (by omega)))
  rw [Nat.ceil_le,Real.logb_le_iff_le_rpow hq hx,Real.rpow_natCast]

def logfloor (a : Can b R k x) (r : Can b R l q) (hx : 0 < x) (hq : 1 < q)
    (h : ⌊Real.logb q x⌋₊+1 ≤ b.H) :
    Can b R (max (max k (max l 1+1)+1) 2+2) (⌊Real.logb q x⌋₊:ℝ) := by
  refine stopAt h (fun i => x < q^(i+1)) (fun i => ?_)
    (fun i hi => a.lt (r.power (n:=i+1) (by omega)))
  rw [← Nat.lt_succ_iff,Nat.floor_lt' (by omega : i+1 ≠ 0),
      Real.logb_lt_iff_lt_rpow hq hx,Real.rpow_natCast]

def snap {m : ℕ} (a : Can b R k x) (hx : x ∈ Set.Icc (0:ℝ) 1) (hm : m ≤ b.H)
    (bits : Can b R 0 (m:ℝ)) :
    Can b R (k+10) (One.Paper.Grid.round m x) := by
  have g := (two (R:=R)).raised bits hm
  have u := g.mul a
  have h : ⌊(2:ℝ)^m*x⌋₊ ≤ 2^b.H := by
    have w := (Nat.floor_le (mul_nonneg (by positivity : 0 ≤ (2:ℝ)^m) hx.1)).trans
      (mul_le_of_le_one_right (by positivity) hx.2)
    exact le_trans (by exact_mod_cast w : ⌊(2:ℝ)^m*x⌋₊ ≤ 2^m)
      (Nat.pow_le_pow_right (by decide) hm)
  have z := u.floor h
  exact ((((z.add half).lt u).test (z.add one) z).div g).up (by omega)

end FixedPoint.Tariff.Can
