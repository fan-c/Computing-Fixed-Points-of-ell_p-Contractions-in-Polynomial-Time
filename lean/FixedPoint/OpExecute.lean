import FixedPoint.OpRational

/-! A denotational evaluator for the source programs. References are
passed through extensions. There is no lookup by real-valued equality
in a frame. The meter charges the chosen branches only, with explicit
allowances for integer conversion, finite loops and primitive calls. -/
noncomputable section
open Finset
namespace FixedPoint.Tariff
open One.Paper

namespace Binary
open Scalar

def plusCost (k : ℕ) (x : Scalar ℝ) : Scalar ℝ := ⟨x.val,k+x.ops⟩

/-- Double from one until the first failing comparison. Only the
termination proof mentions the ideal rounded value. -/
def doubleUntil (up : Bool) (x : ℝ) (n : ℕ) (u : ℝ) (hu : u = 2^n) : Scalar ℝ :=
  if h : (probe up x u).val = true then
    plusCost (probe up x u).ops
      (plusCost 1 (doubleUntil up x (n+1) (u+u) (by rw [hu,← mul_two,pow_succ])))
  else plusCost (probe up x u).ops (down up x n 0 u)
termination_by want up x + 1 - n
decreasing_by
  have v := test up x (m:=2^n) (by positivity)
  simp only [Nat.cast_pow,Nat.cast_ofNat] at v
  have g : 2^n ≤ want up x := v.1.mp (by rw [← hu];exact h)
  have := Nat.lt_two_pow_self (n:=n)
  omega

theorem double_eq (up : Bool) (x : ℝ) (k n : ℕ) (hi : want up x < 2^(n+k)) :
    doubleUntil up x n (2^n) rfl = seek up x (k+1) n (2^n) := by
  have step (i) : (2:ℝ)^i+2^i = 2^(i+1) := by rw [← mul_two,pow_succ]
  induction k generalizing n with
  | zero =>
    have h := test up x (m:=2^n) (by positivity)
    simp only [Nat.cast_pow,Nat.cast_ofNat] at h
    rw [doubleUntil,seek]
    simp only [plusCost,Scalar.bind,dif_neg (mt h.1.mp hi.not_ge),if_neg (mt h.1.mp hi.not_ge)]
  | succ k ih =>
    rw [doubleUntil,seek]
    simp only [plusCost,Scalar.bind,reg,Scalar.add]
    by_cases h : (probe up x (2^n)).val = true
    · have e := ih (n+1) (by rwa [show n+1+k = n+(k+1) by omega])
      simp only [dif_pos h,if_pos h,step,e]
    · simp only [dif_neg h,if_neg h]

def evaluate (up : Bool) (x : ℝ) : Scalar ℝ := doubleUntil up x 0 1 (pow_zero _).symm

theorem evaluate_eq (up : Bool) (x : ℝ) (k : ℕ) (hi : want up x ≤ 2^k) :
    evaluate up x = run up x k := by
  have h := double_eq up x (k+1) 0 (by
    rw [zero_add,pow_succ];have := Nat.two_pow_pos k;omega)
  simpa only [evaluate,run,pow_zero] using h

end Binary

structure Store (R : Ports) where
  get : ∀ {x}, x ∈ₚ R → ℝ
  valid : ∀ {x} (i : x ∈ₚ R), get i = x
  rational : Rational R

variable {R S : Ports} {x : ℝ} {n q l : ℕ} {b : Size}

def Store.one {a : ℝ} (ha : a ∈ Q) : Store (Ports.one a) where
  get _ := a
  valid i := i.down.symm
  rational i := i.down.symm ▸ ha

def Store.pair {a z : ℝ} (ha : a ∈ Q) (hz : z ∈ Q) : Store (Ports.pair a z) where
  get i := Sum.elim (fun _ => a) (fun _ => z) i
  valid i := by cases i with | inl v => exact v.down.symm | inr v => exact v.down.symm
  rational i := by cases i with | inl v => exact v.down.symm ▸ ha | inr v => exact v.down.symm ▸ hz

structure Meter (x : ℝ) (n : ℕ) where
  val : ℝ
  ops : ℕ
  same : val = x
  fits : ops ≤ n

/-- Convert the bits of a structural integer from high to low. -/
def convert (j : ℕ) : Scalar ℝ :=
  if h : j < 2 then ⟨if j = 0 then 0 else 1,1⟩
  else
    let y := convert (j/2)
    ⟨2*y.val + if j%2 = 0 then 0 else 1, y.ops+2⟩
termination_by j
decreasing_by omega

theorem convert_ok (k j : ℕ) (bound : j ≤ 2^k) :
    (convert j).val = j ∧ (convert j).ops ≤ 2*k+2 := by
  induction k generalizing j with
  | zero =>
    simp only [pow_zero] at bound
    interval_cases j <;> rw [convert] <;> norm_num
  | succ k ih =>
    rw [pow_succ] at bound
    rw [convert]
    split
    · interval_cases j <;> norm_num
    · obtain ⟨e,c⟩ := ih (j/2) (by omega)
      dsimp only
      rw [e]
      exact ⟨by split <;> norm_cast <;> omega,by omega⟩

/-- A computed exponent is consumed one unit at a time. -/
def times (x t : ℝ) : ℝ :=
  if _h : t ≤ 0 then 1 else x * times x (t-1)
termination_by ⌈t⌉₊
decreasing_by
  have ht := Nat.ceil_pos.mpr (not_le.mp _h)
  have e : ⌈t-1⌉₊ ≤ ⌈t⌉₊-1 := by
    rw [Nat.ceil_le,Nat.cast_sub ht,Nat.cast_one]
    linarith [Nat.le_ceil t]
  omega

theorem times_eq (x : ℝ) (i : ℕ) : times x i = x^i := by
  induction i with
  | zero => rw [times];norm_num
  | succ i ih =>
    rw [times,dif_neg (not_le.mpr (by positivity))]
    simp [Nat.cast_add,ih,pow_succ']

/-- Execute expression constructors. The value of a branch test is read
from its own result. The unused continuation need not be evaluated. -/
def Steps.execute (h : Steps b R x n) (m : Store R) : Meter x n := by
  induction h with
  | load i => exact ⟨m.get i,0,m.valid i,le_rfl⟩
  | digit d _ => exact ⟨d,1,rfl,le_rfl⟩
  | index j z => exact ⟨(convert j).val,(convert j).ops,(convert_ok _ _ z).1,(convert_ok _ _ z).2⟩
  | binary op _ _ u v =>
    exact ⟨op.act u.val v.val,u.ops+v.ops+4,by rw [u.same,v.same],
      Nat.add_le_add_right (Nat.add_le_add u.fits v.fits) _⟩
  | @branch p _ _ _ _ _ _ t yes no =>
    if test : t.val = 1 then
      have g : p := by simpa [t.same,flag] using test
      let z := yes g
      exact ⟨z.val,t.ops+z.ops+1,z.same,Nat.add_le_add_right (Nat.add_le_add t.fits z.fits) _⟩
    else
      have g : ¬p := fun e => test (by simp [t.same,flag,e])
      let z := no g
      exact ⟨z.val,t.ops+z.ops+1,z.same,Nat.add_le_add_right (Nat.add_le_add t.fits z.fits) _⟩
  | pad _ e v => exact ⟨v.val,v.ops,v.same,v.fits.trans e⟩
  | sum s f k _ u =>
    refine ⟨∑ i : ↥s, (u i i.property).val,∑ i : ↥s, ((u i i.property).ops+2),?_,?_⟩
    · simp only [Meter.same]
      simpa only [attach_eq_univ] using (sum_attach s f)
    · exact (sum_le_sum (s:=univ) (fun (i : ↥s) _ => Nat.add_le_add_right (u i i.property).fits 2)).trans
        (by simp)
  | power _ d a =>
    exact ⟨a.val^d,a.ops+2*d+1,by rw [a.same],by have := a.fits;omega⟩
  | @raised x n m i _ _ a e =>
    exact ⟨times a.val e.val,a.ops+e.ops+3*i+1,by rw [a.same,e.same,times_eq],
      by have := a.fits;have := e.fits;omega⟩
  | @rounding x _ _ up lim a =>
    let z := Binary.evaluate up a.val
    have e : z = Binary.run up x b.H := by
      unfold z
      rw [a.same]
      exact Binary.evaluate_eq _ _ _ lim
    exact ⟨z.val,a.ops+z.ops,by rw [e],by rw [e];exact Nat.add_le_add_right a.fits _⟩

theorem Steps.execute_spec (h : Steps b R x n) (m : Store R) :
    (h.execute m).val = x ∧ (h.execute m).ops ≤ n ∧ (h.execute m).val ∈ Q :=
  ⟨(h.execute m).same,(h.execute m).fits,(h.execute m).same.symm ▸ h.rational m.rational⟩

end FixedPoint.Tariff
