import FixedPoint.RationalAccounting

/-! Find a natural floor or ceiling by rational comparisons. The fuel
bounds execution in the proof. A successful search only uses the
input, the counter, and the successive doublings of one. -/
noncomputable section
namespace FixedPoint.Tariff.Binary
open Scalar

def want (up : Bool) (x : ℝ) := if up then ⌈x⌉₊ else ⌊x⌋₊

def probe (up : Bool) (x m : ℝ) : Scalar Bool :=
  if up then ((reg m).sub (reg 1)).bind fun k => ⟨decide (k < x),1⟩
  else ⟨decide (m ≤ x),1⟩

theorem test (up : Bool) (x : ℝ) {m : ℕ} (h : 0 < m) :
    ((probe up x m).val = true ↔ m ≤ want up x) ∧ (probe up x m).ops ≤ 2 := by
  cases up
  · simp [probe,want,Nat.le_floor_iff' h.ne']
  · obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero h.ne'
    simp [probe,want,Scalar.bind,reg,Scalar.sub,Nat.succ_le_iff,Nat.lt_ceil]

def down (up : Bool) (x : ℝ) : ℕ → ℝ → ℝ → Scalar ℝ
  | 0, a, _ => reg a
  | n+1, a, u =>
    ((reg u).div (reg 2)).bind fun h =>
    ((reg a).add (reg h)).bind fun m =>
    (probe up x m).bind fun t => down up x n (if t then m else a) h

theorem down_ok (up : Bool) (x : ℝ) (n a : ℕ)
    (lo : a ≤ want up x) (hi : want up x < a+2^n) :
    (down up x n a (2^n)).val = (want up x:ℝ) ∧ (down up x n a (2^n)).ops ≤ 4*n := by
  induction n generalizing a with
  | zero =>
    rw [pow_zero] at hi
    have := show a = want up x by omega
    simp [this,down,reg]
  | succ n ih =>
    let m := a+2^n
    have e : (2:ℝ)^(n+1)/2 = 2^n := by rw [pow_succ];ring
    have g : (a:ℝ)+2^n = m := by simp [m]
    have v := test up x (m:=m) (by unfold m;positivity)
    rw [down]
    simp only [Scalar.bind,reg,Scalar.div,Scalar.add,e,g]
    rw [pow_succ] at hi
    by_cases h : m ≤ want up x
    · rw [if_pos (v.1.mpr h)]
      have t := ih m h (by unfold m;omega)
      exact ⟨t.1,by omega⟩
    · rw [if_neg (mt v.1.mp h)]
      have t := ih a lo (lt_of_not_ge h)
      exact ⟨t.1,by omega⟩

def seek (up : Bool) (x : ℝ) : ℕ → ℕ → ℝ → Scalar ℝ
  | 0, _, _ => reg 0
  | k+1, n, u =>
    (probe up x u).bind fun more =>
      if more then ((reg u).add (reg u)).bind fun z => seek up x k (n+1) z
      else down up x n 0 u

theorem seek_ok (up : Bool) (x : ℝ) (k n : ℕ) (hi : want up x < 2^(n+k)) :
    let z := seek up x (k+1) n (2^n)
    z.val = (want up x:ℝ) ∧ z.ops ≤ 3*k+2+4*(n+k) := by
  induction k generalizing n with
  | zero =>
    have h := test up x (m:=2^n) (by positivity)
    rw [Nat.add_zero] at hi
    have f := down_ok up x n 0 (Nat.zero_le _) (by simpa)
    simp only [Nat.cast_zero,Nat.cast_pow,Nat.cast_ofNat] at h f
    simp only [seek,Scalar.bind,if_neg (mt h.1.mp hi.not_ge)]
    exact ⟨f.1,by omega⟩
  | succ k ih =>
    have h := test up x (m:=2^n) (by positivity)
    simp only [Nat.cast_pow,Nat.cast_ofNat] at h
    rw [seek]
    simp only [Scalar.bind]
    split
    · have v := ih (n+1) (by rwa [show n+1+k=n+(k+1) by omega])
      simp only [reg,Scalar.add,← mul_two,← pow_succ]
      exact ⟨v.1,by omega⟩
    · next g =>
      have v := down_ok up x n 0 (Nat.zero_le _) (by simpa using lt_of_not_ge (mt h.1.mpr g))
      simp only [Nat.cast_zero] at v
      exact ⟨v.1,by omega⟩

def run (up : Bool) (x : ℝ) (bits : ℕ) := seek up x (bits+2) 0 1

theorem run_ok (up : Bool) (x : ℝ) (bits : ℕ) (hi : want up x ≤ 2^bits) :
    (run up x bits).val = (want up x:ℝ) ∧ (run up x bits).ops ≤ 7*bits+9 := by
  have u := seek_ok up x (bits+1) 0 (by
    rw [zero_add,pow_succ];have := Nat.two_pow_pos bits;omega)
  simp only [zero_add,pow_zero] at u
  exact ⟨u.1,u.2.trans (by omega)⟩

end FixedPoint.Tariff.Binary
