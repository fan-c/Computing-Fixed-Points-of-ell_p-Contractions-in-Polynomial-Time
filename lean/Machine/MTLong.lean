import Machine.MTReverse

namespace FixedPoint.Binary


/-- Read numerator bits from the most significant end. The state holds
the divisor, unread digits, quotient prefix and partial remainder. -/
abbrev Column := ℕ × Word × ℕ × ℕ
abbrev LongState := {x : Column // x.2.2.2 < x.1}

def longStep (x : Column) : Column :=
  let t := Nat.bit x.2.1.headI x.2.2.2
  (x.1,x.2.1.tail,Nat.bit (decide (x.1 ≤ t)) x.2.2.1,if x.1 ≤ t then t-x.1 else t)

theorem bit_sum (b : Bool) (n : ℕ) : Nat.bit b n = 2*n+b.toNat := by
  cases b <;> simp [Nat.bit]

theorem long_ok (x : LongState) : (longStep x.val).2.2.2 < (longStep x.val).1 := by
  have h := x.property
  have e : (x.val.2.1.headI.toNat) ≤ 1 := by cases x.val.2.1.headI <;> decide
  simp only [longStep,bit_sum]
  split <;> omega

def accum (x : Column) := x.2.2.2 + x.1*x.2.2.1
def readAll (x : Column) := unwind x.2.1 (accum x)

theorem long_stable (x : Column) (h : x.2.1 ≠ []) : readAll (longStep x) = readAll x := by
  rcases x with ⟨d,_|⟨b,w⟩,q,r⟩
  · contradiction
  change unwind w (accum (longStep (d,b::w,q,r))) = unwind w (Nat.bit b (r+d*q))
  congr 1
  simp only [accum,longStep,List.headI_cons,bit_sum,Nat.mul_add,Nat.mul_left_comm d 2]
  split
  next h => rw [decide_eq_true h,Bool.toNat_true,Nat.mul_one];omega
  next h => rw [decide_eq_false h,Bool.toNat_false,Nat.mul_zero];omega

def longOut (x : Column) := (readAll x / x.1, readAll x % x.1)
def longSpace (x : Column) := 8*(x.1.size+x.2.1.length+x.2.2.1.size)+7
theorem long_fits (x : LongState) : mass x.val ≤ longSpace x.val := by
  have := Nat.size_le_size x.property.le
  have := mass_nat x.val.1
  have := mass_word x.val.2.1
  have := mass_nat x.val.2.2.1
  have := mass_nat x.val.2.2.2
  simp only [mass_prod,longSpace]
  omega

theorem long_smaller (x : Column) (h : x.2.1 ≠ []) :
    longSpace (longStep x) ≤ longSpace x := by
  have t := List.length_pos_iff.mpr h
  have v := size_bit_le (decide (x.1 ≤ Nat.bit x.2.1.headI x.2.2.2)) x.2.2.1
  simp only [longSpace,longStep,List.length_tail]
  omega

theorem long_end (d q r : ℕ) (h : r < d) : longOut (d,[],q,r) = (q,r) := by
  change ((r+d*q)/d,(r+d*q)%d) = (q,r)
  rw [Nat.add_mul_div_left _ _ (by omega : 0 < d),Nat.div_eq_of_lt h,Nat.zero_add,
    Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt h]

end FixedPoint.Binary
