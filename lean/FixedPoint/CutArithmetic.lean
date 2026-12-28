import FixedPoint.DirectCut
import FixedPoint.Scalar

/-! A dense scalar implementation of a central cut. The product recomputes
each stretch entry on demand, which gives a cubic bound without assumptions
about common-subexpression elimination. -/
noncomputable section
open Matrix Finset
namespace FixedPoint.Ellipsoid.Dense
open Scalar
variable {I : Type} [Fintype I] [DecidableEq I]

def pull (A : Matrix I I ℝ) (g : I → ℝ) :=
  table fun j => Scalar.sum univ fun i => (reg (g i)).mul (reg (A i j))

def normal (v : I → ℝ) :=
  table fun j =>
    let d := Scalar.sum univ fun i => (reg (v i)).mul (reg (v i))
    let s : Scalar ℝ := ⟨Real.sqrt d.val,d.ops+1⟩
    ((reg 1).div s).mul (reg (v j))

def center (e : Shape I) (u : I → ℝ) (t : ℝ) :=
  table fun i => (reg (e.c i)).add (Scalar.sum univ fun j =>
    (reg (e.A i j)).mul (((reg t).div ((reg 1).add (reg t))).mul (reg (u j))))

def entry (u : I → ℝ) (a t : ℝ) (i j : I) :=
  let b := ((reg a).div ((reg 1).add (reg t))).sub (reg 1)
  let c := (b.mul (reg (u i))).mul (reg (u j))
  ((reg 1).div (reg a)).mul ((reg ((1 : Matrix I I ℝ) i j)).add c)

def product (A : Matrix I I ℝ) (u : I → ℝ) (a t : ℝ) :=
  table fun i => table fun j => Scalar.sum univ fun k =>
    (reg (A i k)).mul (entry u a t k j)

omit [DecidableEq I] in
theorem pull_eq (A : Matrix I I ℝ) (g : I → ℝ) : (pull A g).val = g ᵥ* A := rfl

omit [DecidableEq I] in
theorem normal_eq (v : I → ℝ) : (normal v).val = direction v := by
  funext i
  simp only [normal,table,reg,Scalar.sum,mul,div,direction,Pi.smul_apply,smul_eq_mul,one_div]
  rfl

omit [DecidableEq I] in
theorem center_eq (e : Shape I) (u : I → ℝ) (t : ℝ) :
    (center e u t).val = e.c + e.A *ᵥ ((t/(1+t)) • u) := rfl

omit [Fintype I] in
theorem entry_eq (u : I → ℝ) (a t : ℝ) (i j : I) :
    (entry u a t i j).val = stretch u a t i j := by
  simp [entry,reg,Scalar.add,Scalar.sub,mul,div,stretch,Matrix.mul_apply,mul_assoc]

theorem product_eq (A : Matrix I I ℝ) (u : I → ℝ) (a t : ℝ) :
    Matrix.of (product A u a t).val = A * stretch u a t := by
  ext i j
  simp only [Matrix.of_apply,product,table,Scalar.sum,mul,reg,entry_eq,Matrix.mul_apply]

def update (e : Shape I) (v : I → ℝ) :=
  (normal v).bind fun u =>
  ((reg 1).div (reg (Fintype.card I:ℝ))).bind fun t =>
    let a : Scalar ℝ := if (Fintype.card I:ℝ) = 1 then ⟨1,1⟩ else ⟨Real.sqrt (1-t^2),4⟩
    a.bind fun b =>
      let c := center e u t
      let A := product e.A u b t
      (⟨⟨c.val,Matrix.of A.val⟩,c.ops+A.ops⟩ : Scalar (Shape I))

def cut (e : Shape I) (g : I → ℝ) :=
  (pull e.A g).bind fun v =>
    let f := if v = 0 then reg e else update e v
    (⟨f.val,Fintype.card I + f.ops⟩ : Scalar (Shape I))

theorem update_eq (e : Shape I) (v : I → ℝ) :
    (update e v).val =
      let u := direction v
      let t := 1/(Fintype.card I:ℝ)
      (⟨e.c + e.A *ᵥ ((t/(1+t)) • u),e.A * stretch u (axis (Fintype.card I)) t⟩ : Shape I) := by
  simp only [update,Scalar.bind,reg,div,normal_eq,center_eq,product_eq,axis]
  split <;> rfl

theorem cut_eq (e : Shape I) (g : I → ℝ) : (cut e g).val = advance e g := by
  simp only [cut,Scalar.bind,pull_eq,advance]
  split
  · rfl
  · exact update_eq _ _

def work (n : ℕ) := n*(n*2) + n + (n*(n*2+3) + (1+(4+(n*(n*5+1) + n*(n*(n*10))))))

theorem cut_work (e : Shape I) (g : I → ℝ) : (cut e g).ops ≤ work (Fintype.card I) := by
  simp only [cut,update,pull,Scalar.bind,normal,center,product,entry,table,Scalar.sum,
    reg,mul,Scalar.add,Scalar.sub,div,sum_const,card_univ,smul_eq_mul,work]
  split_ifs <;> simp only <;> ring_nf <;> omega

theorem cubic {n : ℕ} (h : 1 ≤ n) : work n ≤ 32*n^3 := by
  have h₂ : n ≤ n^2 := by nlinarith
  have h₃ : n^2 ≤ n^3 := pow_le_pow_right₀ h (by decide)
  unfold work
  nlinarith

theorem cut_ops [Nonempty I] (e : Shape I) (g : I → ℝ) :
    (cut e g).ops ≤ 32*(Fintype.card I)^3 :=
  (cut_work e g).trans (cubic Fintype.card_pos)

end FixedPoint.Ellipsoid.Dense
