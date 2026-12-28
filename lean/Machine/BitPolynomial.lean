import Machine.BitMachine

noncomputable section
namespace FixedPoint.Bits
open Tariff
variable {b : Size} {s r i c : ℕ}

theorem explicitWidth (b : Size) (s r i : ℕ) :
    width b s r i = (b.H^104+s+2)^((r+3)^i) := by
  induction i with
  | zero => simp [width]
  | succ i ih => rw [width,ih,← pow_mul,pow_succ (r+3)]

def degree (r c : ℕ) := (r+3)^32 * (40+9*c)
def polynomial (b : Size) (s r c : ℕ) := (b.H^104+s+2)^degree r c

theorem budget {n : ℕ} (h : n ≤ b.H^104) :
    time b (width b s r 32) n c ≤ polynomial b s r c := by
  let W := width b s r 32
  let N := slots b n
  let F := stride W N
  let L := region W N
  have big := basis b s r 32
  have u : b.H ≤ b.H^104 := by simpa using b.grow (by decide : 1 ≤ 104)
  have z : 1024 ≤ W := by unfold W;have := b.ample;omega
  have a : 1 ≤ W := by omega
  have d : b.H+1 ≤ W := by unfold W;omega
  have e : n+1 ≤ W := by unfold W;omega
  have mono {v w : ℕ} (h : v ≤ w) : W^v ≤ W^w := Nat.pow_le_pow_right a h
  have room (k : ℕ) : 1024*W^k ≤ W^(k+1) := by rw [pow_succ'];exact Nat.mul_le_mul_right _ z
  have z₂ : 1024*W ≤ W^2 := by simpa using room 1
  have ns : N ≤ W^3 := by
    unfold N slots
    rw [show 3=2+1 by decide,pow_succ' W 2]
    exact Nat.mul_le_mul d (by omega)
  have fs : F+1 ≤ W^5 := by
    have z₃ : W ≤ W^3 := by simpa using mono (by decide : 1 ≤ 3)
    have x : 1024*W^3 ≤ W^4 := room 3
    have y := mono (by decide : 4 ≤ 5)
    unfold F stride;omega
  have ls : L+2 ≤ W^9 := by
    have x := Nat.mul_le_mul ns (Nat.le_of_succ_le fs)
    rw [← pow_add] at x
    change N*F ≤ W^8 at x
    have y : 1024*W^8 ≤ W^9 := room 8
    have t : W ≤ W^8 := by simpa using mono (by decide : 1 ≤ 8)
    change N*F+1+2 ≤ W^9
    omega
  have prim : primitive F ≤ W^21 := by
    have x := Nat.mul_le_mul z (Nat.pow_le_pow_left fs 4)
    rw [← pow_mul,← pow_succ'] at x
    exact x
  have scan : 64*(L+1)^3 ≤ W^28 := by
    have x := Nat.mul_le_mul (by omega : 64 ≤ W) (Nat.pow_le_pow_left (show L+1 ≤ W^9 by omega) 3)
    rw [← pow_mul,← pow_succ'] at x
    exact x
  have lib : (L+2)^(c+1) ≤ W^(9*(c+1)) := by rw [pow_mul];exact Nat.pow_le_pow_left ls _
  have fee : visitFee W N c ≤ W^(38+9*c) := by
    have x := prim.trans (mono (by omega : 21 ≤ 37+9*c))
    have y := scan.trans (mono (by omega : 28 ≤ 37+9*c))
    have t := lib.trans (mono (by omega : 9*(c+1) ≤ 37+9*c))
    change 64*(L+1)^3 + primitive F + (L+2)^(c+1) ≤ _
    have o := room (37+9*c)
    rw [show 37+9*c+1=38+9*c by omega] at o
    omega
  have x := Nat.mul_le_mul (show 2*n+b.H+4 ≤ W^2 by omega) fee
  rw [← pow_add,show 2+(38+9*c)=40+9*c by omega] at x
  unfold polynomial degree
  rw [pow_mul,← explicitWidth]
  exact x

variable {R : Ports} {P : Ports → Type} {A : API} {n q l j : ℕ}

theorem charge (a : Code b (scaleBand b s r) A R n q l P i j)
    (z : Device (scaleBand b s r) A) (v : fits R (width b s r i)) (h : j ≤ 32)
    (hn : n ≤ b.H^104) :
    (tariff a z v h c).ticks ≤ polynomial b s r c :=
  (tariff a z v h c).limit.trans (budget hn)

end FixedPoint.Bits
