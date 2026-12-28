import FixedPoint.Profiles

/-! A dyadic splitter with no mesh or distribution argument. Each call
visits exactly one node and only the accepted splits create children. -/
noncomputable section
namespace FixedPoint.Partition
namespace Split
open Scalar

def compare (B K R m : ℝ) (read : ℝ → Scalar ℝ) (w x : ℝ) : Scalar Bool :=
  let h := (reg w).div (reg 2)
  let r := (reg B).mul h
  let a := ((reg x).sub r).bind read
  let b := ((reg x).add r).bind read
  branch (b.sub a) ((reg 1).div (reg R)) (fun _ =>
    branch ((reg K).mul (reg w)) ((((reg m).sub (reg x)).abs).sub h)
      (fun _ => reg false) (fun _ => reg true)) (fun _ => reg true)

theorem compare_eq (B K R m : ℝ) (read : ℝ → Scalar ℝ) (w x : ℝ) :
    (compare B K R m read w x).val = true ↔
    1/R < (read (x+B*(w/2))).val - (read (x-B*(w/2))).val ∨ |m-x|-w/2 < K*w := by
  simp only [compare,branch,Scalar.bind,reg,sub,add,mul,div,Scalar.abs]
  split_ifs <;> simp <;> grind

theorem compare_ops (B K R m : ℝ) (read : ℝ → Scalar ℝ) (w x : ℝ)
    {C : ℕ} (h : ∀ z, (read z).ops ≤ C) :
    (compare B K R m read w x).ops ≤ 16 + 2*C := by
  have a := h (x-B*(w/2))
  have b := h (x+B*(w/2))
  simp only [compare,branch,Scalar.bind,reg,sub,add,mul,div,Scalar.abs]
  split_ifs <;> simp only <;> omega

abbrev Bare (l r : ℝ) := Chain (fun _ => True) l r
def strip {p : Tile → Prop} {l r : ℝ} (c : Chain p l r) : Bare l r :=
  c.retest _ (fun _ _ => trivial)

theorem mid {l r : ℝ} (hl : 0 ≤ l) (hr : r ≤ 1) {d : ℕ} (len : r-l = width d) :
    (l+r)/2 ∈ Set.Icc (0:ℝ) 1 := by
  constructor <;> linarith [positive d]

theorem half (d : ℕ) : width (d+1) = width d/2 := by
  unfold width
  rw [pow_succ]
  ring

/-- The midpoint and radius use two operations each, using the supplied
length identity to read width as r−l. Branching and updating the child
indices are charged in the remaining four slots. -/
def leaf (d : ℕ) (l r : ℝ) (hl : 0 ≤ l) (hr : r ≤ 1) (len : r-l = width d)
    (last : Prop) : Bare l r :=
  Chain.one ⟨(l+r)/2,width d/2,mid hl hr len,half_pos (positive d),last⟩ trivial
    (by dsimp;linarith) (by dsimp;linarith)

def run (B K R m : ℝ) (read : ℝ → Scalar ℝ) :
    (fuel d : ℕ) → (l r : ℝ) → 0 ≤ l → r ≤ 1 → r-l = width d → Scalar (Bare l r)
  | 0,d,l,r,hl,hr,len => ⟨leaf d l r hl hr len True,8⟩
  | f+1,d,l,r,hl,hr,len =>
    let x := (l+r)/2
    let test := compare B K R m read (width d) x
    if test.val = true then
      let u := run B K R m read f (d+1) l x hl (mid hl hr len).2
        (by rw [half];unfold x;linarith)
      let v := run B K R m read f (d+1) x r (mid hl hr len).1 hr
        (by rw [half];unfold x;linarith)
      ⟨u.val.join v.val,8+test.ops+u.ops+v.ops⟩
    else ⟨leaf d l r hl hr len False,8+test.ops⟩

theorem visits (B K R m : ℝ) (read : ℝ → Scalar ℝ) {C : ℕ}
    (h : ∀ z, (read z).ops ≤ C) (f d : ℕ)
    (l r : ℝ) (hl : 0 ≤ l) (hr : r ≤ 1) (len : r-l = width d) :
    let w := run B K R m read f d l r hl hr len
    w.ops + (24+2*C) ≤ w.val.n * (2*(24+2*C)) := by
  dsimp only
  induction f generalizing d l r with
  | zero =>
    rw [run]
    simp only [leaf,Chain.one]
    omega
  | succ f ih =>
    let x := (l+r)/2
    have a := ih (d+1) l x hl (mid hl hr len).2 (by rw [half];unfold x;linarith)
    have b := ih (d+1) x r (mid hl hr len).1 hr (by rw [half];unfold x;linarith)
    have c := compare_ops B K R m read (width d) x h
    unfold x at a b c
    rw [run]
    simp only
    split
    · simp only [Chain.join,Nat.add_mul]
      omega
    · simp only [leaf,Chain.one]
      omega

def root (B K R m : ℝ) (read : ℝ → Scalar ℝ) (H : ℕ) :=
  run B K R m read H 0 0 1 le_rfl le_rfl (by simp [width])

theorem root_ops (B K R m : ℝ) (read : ℝ → Scalar ℝ) {C : ℕ}
    (h : ∀ z, (read z).ops ≤ C) (H : ℕ) :
    (root B K R m read H).ops ≤ (root B K R m read H).val.n * (2*(24+2*C)) :=
  (Nat.le_add_right _ _).trans (visits B K R m read h H 0 0 1 le_rfl le_rfl (by simp [width]))

end Split
end FixedPoint.Partition
