import Legacy.Register

/-! The only changing real arrays are knots and interval densities.
Recover the old density on a refined open interval by two primitive
sums and one division. This avoids evaluating an unevaluated history
function at any new real input. -/
noncomputable section
open Finset
namespace FixedPoint.Wire
open Code
namespace Density

inductive Port (n : ℕ) where
  | lo (i : Fin n)
  | hi (i : Fin n)
  | w (i : Fin n)
  | a | b

structure Row (n : ℕ) where
  lo : Fin n → ℝ
  hi : Fin n → ℝ
  w : Fin n → ℝ

variable {n : ℕ}

def load (v : Row n) (a b : ℝ) : Port n → ℝ
  | .lo i => v.lo i
  | .hi i => v.hi i
  | .w i => v.w i
  | .a => a
  | .b => b

def integral (x : Code (Port n)) : Code (Port n) :=
  loop fun i : Fin n => calc2 .mul (read (.w i))
    (calc2 .max (read (.lo i)) (calc2 .min x (read (.hi i))))

def cdf (n : ℕ) : Code (Port n) :=
  calc2 .div
    (calc2 .sub (integral (calc2 .min (read .a) (nat 1))) (integral (calc2 .min (read .a) (nat 0))))
    (calc2 .sub (integral (nat 1)) (integral (nat 0)))

def old (n : ℕ) : Code (Port n) :=
  calc2 .div (calc2 .sub (integral (read .b)) (integral (read .a)))
    (calc2 .sub (read .b) (read .a))

theorem count (n : ℕ) : (cdf n).bill = 18*n+3 ∧ (old n).bill = 8*n+3 := by
  simp only [cdf,old,integral,bill,sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
  constructor <;> omega

def registers (p : Profile) : Row p.n :=
  ⟨fun i => p.edge i.val,fun i => p.edge (i.val+1),fun i => p.weight i.val⟩

theorem area (p : Profile) (a b : ℝ) (x : Code (Port p.n)) :
    (integral x).eval (load (registers p) a b) =
    p.primitive (x.eval (load (registers p) a b)) := by
  simp only [integral,eval,Op.act,load,registers,Profile.primitive,Profile.clamp]
  exact Fin.sum_univ_eq_sum_range (fun i => p.weight i *
    Profile.clamp (p.edge i) (p.edge (i+1)) (x.eval (load (registers p) a b))) p.n

theorem cdf_eq (p : Profile) (x : ℝ) :
    (cdf p.n).eval (load (registers p) x x) = p.read x := by
  rw [cdf,eval,eval,eval,area,area,area,area]
  simp only [eval,load,Op.act,Nat.cast_zero,Nat.cast_one,Profile.read_eq]

theorem inherited (p q : Profile) (marks : p.marks ⊆ q.marks) (i : Fin q.n) :
    let a := q.edge i.val
    let b := q.edge (i.val+1)
    (old p.n).eval (load (registers p) a b) = p.f ((a+b)/2) := by
  intro a b
  let v : Profile := ⟨q.marks,p.f,fun _ _ h => p.flat _ _ (fun z hz => h z (marks hz))⟩
  have const : ∀ x, a < x → x < b → p.f x = p.f ((a+b)/2) :=
    fun _ l u => (v.constant_on (k := i.val) i.isLt l u).symm
  have h : 0 ≤ a ∧ a < b ∧ b ≤ 1 := q.interval i.isLt
  rw [old,eval,eval,area,area]
  change (p.primitive b-p.primitive a)/(b-a) = _
  rw [p.increment h.1 h.2.2 h.2.1.le const,mul_div_cancel_right₀ _ (sub_pos.mpr h.2.1).ne']

/-- Reading the sorted key array never calls the density. -/
def left (p : Profile) (i : Fin p.n) := p.orderedKeys.val ⟨i.val,i.isLt.trans p.last⟩
def right (p : Profile) (i : Fin p.n) :=
  p.orderedKeys.val ⟨i.val+1,lt_of_le_of_lt i.isLt p.last⟩

theorem sorted (p : Profile) (i : Fin p.n) :
    left p i = p.edge i.val ∧ right p i = p.edge (i.val+1) := by
  simp only [left,right,p.ordered_eq,Profile.edge,dif_pos (i.isLt.trans p.last),
    dif_pos (lt_of_le_of_lt i.isLt p.last : i.val+1 < p.keys.card),and_self]

def readAt (v : Row n) (x : ℝ) := (cdf n).eval (load v x x)

theorem pointwise (p : Profile) (v : Row p.n) (e : v = registers p) :
    readAt v = p.read := by
  subst v
  exact funext (cdf_eq p)

end Density
end FixedPoint.Wire
