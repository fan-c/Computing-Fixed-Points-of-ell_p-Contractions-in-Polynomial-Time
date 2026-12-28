import Machine.BitReport

/-! A binary tape implementation bound. A tape visit has a finite
addressing pass, optional fraction reduction and an optional external
record. The external service fee is specified per invocation only. -/
noncomputable section
open Finset
namespace FixedPoint.Bits
open Tariff

def divisions (a b : ℕ) : ℕ :=
  if h : b = 0 then 0 else divisions b (a%b) + 1
termination_by b
decreasing_by exact Nat.mod_lt _ (Nat.pos_of_ne_zero h)

theorem halves (a b : ℕ) (p : 0 < b) : b % (a%b) < (b+1)/2 ∨ a%b = 0 := by
  let r := a%b
  by_cases e : r = 0
  · exact .inr e
  have h : r < b := Nat.mod_lt _ p
  have u : b%r < r := Nat.mod_lt _ (Nat.pos_of_ne_zero e)
  left
  change b%r < _
  by_cases t : 2*r ≤ b
  · omega
  · have f := Nat.mod_eq_sub_mod h.le
    rw [f,Nat.mod_eq_of_lt (by omega)]
    omega

theorem divisionCount (k a b : ℕ) (h : b < 2^k) : divisions a b ≤ 2*k := by
  induction k generalizing a b with
  | zero =>
    have : b = 0 := by simp only [pow_zero] at h;omega
    rw [divisions,dif_pos this]
  | succ k ih =>
    rw [divisions]
    by_cases u : b = 0
    · rw [dif_pos u];omega
    rw [dif_neg u,divisions]
    by_cases t : a%b = 0
    · rw [dif_pos t];omega
    rw [dif_neg t]
    rw [pow_succ] at h
    have m := (halves a b (Nat.pos_of_ne_zero u)).resolve_right t
    have z := ih (a%b) (b%(a%b)) (by omega)
    omega

/-- Multitape schoolbook arithmetic. One long-division or multiplication
pass scans at most 32 extended tracks for each input position. The
constant part includes the two cross products and exact divisions. -/
def reduceFee (w a b : ℕ) := (divisions a b + 8) * (32*(w+1)^2)

theorem reduceCost (w a b : ℕ) (h : b < 2^w) :
    reduceFee w a b ≤ primitive w := by
  have u := divisionCount w a b h
  have c := Nat.mul_le_mul_right (32*(w+1)^2) (show divisions a b + 8 ≤ 8*(w+1) by omega)
  unfold reduceFee primitive
  refine c.trans ?_
  have x := Nat.pow_le_pow_right (by omega : 0 < w+1) (by decide : 3 ≤ 4)
  calc
    _ = 256*(w+1)^3 := by ring
    _ ≤ _ := Nat.mul_le_mul (by decide) x

/-- Sequential scans of the marked tape, including a quadratic loop
over locations for finite index routing. A pass pays its full length. -/
def sweep (L : ℕ) := (∑ _ : Fin (L+1), (∑ _ : Fin (L+1), 64*(L+1)))

theorem sweepCost (L : ℕ) : sweep L = 64*(L+1)^3 := by
  simp [sweep];ring

/-- The fee contract is on a single LP, EAH internal stage or oracle
exchange of the specified bit length. Controller callbacks are separate.
I/O, calls with a zero objective and backend workspace are included. -/
structure External (c : ℕ) where
  ticks : ℕ → ℕ
  localTime : ∀ m, ticks m ≤ (m+2)^(c+1)

structure Event (W N : ℕ) where
  bits : ℕ
  bitsFit : bits ≤ region W N
  num : ℕ
  den : ℕ
  numerator : num < 2^stride W N
  denominator : den < 2^stride W N

def duration {W N c : ℕ} (p : External c) (e : Event W N) :=
  sweep (region W N) + reduceFee (stride W N) e.num e.den + p.ticks e.bits

theorem eventCost {W N c : ℕ} (p : External c) (e : Event W N) :
    duration p e ≤ visitFee W N c := by
  unfold duration visitFee
  rw [sweepCost]
  exact Nat.add_le_add (Nat.add_le_add_left (reduceCost _ _ _ e.denominator) _)
    ((p.localTime _).trans (Nat.pow_le_pow_left (Nat.add_le_add_right e.bitsFit 2) _))

theorem eventSpace {W N : ℕ} {u v s t : ℤ}
    (a : u.natAbs ≤ 2^W) (b : v.natAbs ≤ 2^W) (d : s.natAbs ≤ 2^W)
    (e : t.natAbs ≤ 2^W) :
    (u*v+s*t).natAbs < 2^stride W N ∧ (u*v-s*t).natAbs < 2^stride W N ∧
    (u*v).natAbs < 2^stride W N := by
  obtain ⟨z,g,f⟩ := cross a b d e
  have pos : 2^(2*W+1) < (2:ℕ)^stride W N :=
    Nat.pow_lt_pow_right (by decide) (by unfold stride;omega)
  exact ⟨g.trans_lt pos,f.trans_lt pos,
    z.trans_lt (Nat.pow_lt_pow_right (by decide) (by unfold stride;omega))⟩

variable {b : Size} {A : API} {R : Ports} {n j q l r s c : ℕ}
    {J : Type} {x : J → ℝ}

/-- Bit time at the binary oracle interface. Realizing these local
operations on a specific machine is separate from this bound. -/
def runsWithin (a : Job b s r A R x n q l j) (c : ℕ) :=
  ∀ p : External c, ∀ e : Fin ((a.bill c).visits+b.H+4) →
      Event (width b s r 32) (slots b n),
    (∑ i, duration p (e i)) ≤ polynomial b s r c

theorem Job.tapeTime (a : Job b s r A R x n q l j) (c : ℕ) : runsWithin a c :=
  fun p e => a.simulate c _ (fun i => eventCost p (e i))

end FixedPoint.Bits
