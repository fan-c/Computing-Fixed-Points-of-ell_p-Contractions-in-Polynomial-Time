import FixedPoint.DraftLocal
import FixedPoint.Initialization

/-! Forward scalar programs for the draft's polynomial feature block
and index search. The prefix array is extended once per coefficient.
The search does not materialize the possibly very fine grid. -/
noncomputable section
open Finset
namespace FixedPoint.Draft
open Scalar Taylor

def buildBlock (a r δ : ℝ) : ℕ → Scalar (ℝ × (ℕ → ℝ))
  | 0 => reg (1,fun _ => a)
  | i+1 => (buildBlock a r δ i).bind fun z =>
    ((((reg r).sub (reg (i:ℝ))).mul (reg δ)).mul (reg z.1)).div
        ((reg (i:ℝ)).add (reg 1)) |>.bind fun next =>
      ((reg (z.2 i)).add ((reg a).mul (reg next))).bind fun v =>
        reg (next,fun j => if j = i+1 then v else z.2 j)

theorem block_spec (a r δ : ℝ) (n : ℕ) :
    let u := buildBlock a r δ n
    u.val.1 = b r δ n ∧ (∀ j ≤ n, u.val.2 j = partialSum a r δ j) ∧ u.ops = 7*n := by
  induction n with
  | zero => simp [buildBlock,reg,b,partialSum]
  | succ n ih =>
    obtain ⟨h,l,c⟩ := ih
    simp only [buildBlock,Scalar.bind,reg,Scalar.add,Scalar.mul,Scalar.sub,Scalar.div,h,c]
    refine ⟨rfl,?_,by omega⟩
    intro j hj
    rcases hj.eq_or_lt with eq|lt
    · subst j
      rw [if_pos rfl,l n le_rfl,partialSum,partialSum,sum_range_succ _ (n+1)]
      rfl
    · rw [if_neg lt.ne]
      exact l j (Nat.le_of_lt_succ lt)

def readBlock (t : ℝ) (n : ℕ) (x : ℕ → ℝ) :=
  let pow := Initialize.powNat (reg t)
  (Scalar.sum (range n) (fun k => ((pow k).sub (pow (k+1))).mul (reg (x k)))).add
    ((pow n).mul (reg (x n)))

theorem read_spec (t : ℝ) (n : ℕ) (x : ℕ → ℝ) :
    (readBlock t n x).val = read t n x ∧ (readBlock t n x).ops = 5*n+3 := by
  refine ⟨rfl,?_⟩
  simp only [readBlock,Initialize.powNat,reg,Scalar.sum,Scalar.mul,Scalar.sub,Scalar.add,
    sum_const,card_range,smul_eq_mul]
  ring

def seek (f : ℕ → Scalar ℝ) : ℕ → ℕ → ℕ → Scalar ℕ
  | 0,l,_ => reg l
  | n+1,l,u =>
    let m := l + 2^n
    if m < u then
      branch (f m) (reg 0) (fun _ => seek f n l m) (fun _ => seek f n m u)
    else seek f n l u

theorem seek_spec (f : ℕ → Scalar ℝ) {B : ℕ} (hf : ∀ j, (f j).ops ≤ B)
    (n l u : ℕ) (h : l < u) (len : u ≤ l + 2^n)
    (a : 0 < (f l).val) (b : (f u).val ≤ 0) :
    let z := seek f n l u
    z.val = (bisect (fun j => (f j).val) n l u h len a b).i ∧ z.ops ≤ n*(B+1) := by
  induction n generalizing l u with
  | zero => rw [seek,bisect];exact ⟨rfl,Nat.zero_le _⟩
  | succ n ih =>
    rw [seek,bisect,Nat.succ_mul]
    dsimp only [branch,reg]
    let m := l+2^n
    rw [pow_succ] at len
    have cost := hf m
    by_cases z : m < u
    · rw [if_pos z,dif_pos z]
      by_cases w : (f m).val ≤ 0
      · rw [if_pos w,dif_neg (not_lt.mpr w)]
        obtain ⟨e,t⟩ := ih l m (Nat.lt_add_of_pos_right (by positivity)) le_rfl a w
        exact ⟨e,by dsimp only [m] at cost t ⊢; omega⟩
      · rw [if_neg w,dif_pos (lt_of_not_ge w)]
        obtain ⟨e,t⟩ := ih m u z (by unfold m;omega) (lt_of_not_ge w) b
        exact ⟨e,by dsimp only [m] at cost t ⊢; omega⟩
    · rw [if_neg z,dif_neg z]
      obtain ⟨e,t⟩ := ih l u h (le_of_not_gt z) a b
      exact ⟨e,t.trans (Nat.le_add_right _ _)⟩

def findRoot (f : ℕ → Scalar ℝ) (n k : ℕ) :=
  (seek f n 0 k).bind fun i =>
    (f i).bind fun x => (f (i+1)).bind fun y =>
      ((reg x).div ((reg x).sub (reg y))).bind fun t => reg (i,t)

/-- The two initial endpoint readings and sign tests may be charged
separately. The function reports the cell index and interpolation weight. -/
theorem findRoot_spec (f : ℕ → Scalar ℝ) {B : ℕ} (hf : ∀ j, (f j).ops ≤ B)
    (n k : ℕ) (hk : 0 < k) (sz : k ≤ 2^n)
    (a : 0 < (f 0).val) (b : (f k).val ≤ 0) :
    let u := findRoot f n k
    let i := u.val.1
    let t := u.val.2
    i < k ∧ t ∈ Set.Icc (0:ℝ) 1 ∧ mix t (f i).val (f (i+1)).val = 0 ∧
      u.ops ≤ n*(B+1)+2*B+2 := by
  have w := seek_spec f hf n 0 k hk (by simpa using sz) a b
  have ans := root (fun j => (f j).val) n k hk sz a b
  have co := w.2
  dsimp only [findRoot,Scalar.bind,reg,Scalar.div,Scalar.sub]
  have y := hf (seek f n 0 k).val
  have z := hf ((seek f n 0 k).val+1)
  refine ⟨?_,?_,?_,by omega⟩
  · rw [w.1];exact ans.1
  · rw [w.1];exact ans.2.1
  · rw [w.1];exact ans.2.2

end FixedPoint.Draft
