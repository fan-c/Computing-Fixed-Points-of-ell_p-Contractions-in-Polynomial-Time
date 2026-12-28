import FixedPoint.SignedTables
import FixedPoint.BandArithmetic

/-! Residual estimates reuse the rounded query point as output. The two
rounded endpoints of a new band are obtained by scalar digit scans. -/
noncomputable section
open Finset
namespace FixedPoint.One
namespace Input
variable {J : Type} [Fintype J] (P : Input J)
def levels := Params.degree (P.γ*P.τ₀/(32*Fintype.card J))
variable [Nonempty J]
def depth := bits (Fintype.card J) P.precision + bits (Fintype.card J) (P.τ₀/4)
end Input

namespace Counting
open Scalar Bands

def accumulate : List Band → ℝ → Scalar ℝ
  | [],x => reg x
  | e::es,x => (accumulate es x).bind fun y =>
    let plus := branch (reg x) (reg e.a) (fun _ => reg 0) (fun _ =>
      branch (reg e.b) (reg x) (fun _ => (reg e.r).sub (reg e.l))
        (fun _ => (reg y).sub (reg e.l)))
    ((reg y).add ((reg boost).mul plus)).div
      ((reg 1).add ((reg boost).mul ((reg e.r).sub (reg e.l))))

theorem accumulate_eq (es : List Band) (x : ℝ) : (accumulate es x).val = Bands.eval es x := by
  induction es with
  | nil => rw [accumulate,Bands.eval];rfl
  | cons e es ih =>
    rw [accumulate,Bands.eval]
    simp only [addMass,Scalar.bind,reg,add,sub,mul,div,branch,ih]
    split_ifs <;> rfl

theorem accumulate_ops (es : List Band) (x : ℝ) : (accumulate es x).ops ≤ 10*es.length := by
  induction es with
  | nil => simp [accumulate,reg]
  | cons e es ih =>
    rw [accumulate,List.length_cons]
    simp only [Scalar.bind,reg,add,sub,mul,div,branch]
    split_ifs <;> simp only <;> omega

def ceiling (n : ℕ) (x : ℝ) :=
  (index x n).bind fun k => branch ((pow2 n).mul (reg x)) (reg k)
    (fun _ => reg k) (fun _ => (reg k).add (reg 1))

theorem ceiling_eq (n : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) :
    (ceiling n x).val = (⌈(2:ℝ)^n*x⌉₊:ℝ) := by
  simp only [ceiling,Scalar.bind,index_eq,branch,reg,pow2,mul,add,digits_ceil hx]
  split <;> simp

theorem ceiling_ops (n : ℕ) (x : ℝ) : (ceiling n x).ops ≤ 5*(n+1) := by
  have := index_ops x n
  simp only [ceiling,Scalar.bind,branch,reg,pow2,mul,add]
  split <;> simp only <;> omega

def record (n : ℕ) (es : List Band) (x y : ℝ) :=
  (ceiling n x).bind fun u =>
    (index y n).bind fun v =>
      ((reg u).div (pow2 n)).bind fun a =>
        ((branch (reg u) (reg v) (fun _ => reg v) (fun _ => reg u)).div (pow2 n)).bind fun b =>
          (accumulate es a).bind fun l => (accumulate es b).bind fun r =>
            reg ((⟨a,b,l,r⟩ : Band)::es)

theorem record_eq (n : ℕ) (es : List Band) {x y : ℝ}
    (hx : x ∈ Set.Icc (0:ℝ) 1) (hy : y ∈ Set.Icc (0:ℝ) 1) :
    (record n es x y).val = push (2^n) es x y := by
  simp only [record,Scalar.bind,branch,reg,pow2,div,ceiling_eq n hx,index_eq,
    digits_floor hy,accumulate_eq,push,left,right,Nat.cast_pow,Nat.cast_ofNat,
    Nat.cast_max]
  split
  · rw [max_eq_right (by assumption)]
  · rw [max_eq_left (le_of_not_ge (by assumption))]

theorem record_ops (n : ℕ) (es : List Band) (x y : ℝ) :
    (record n es x y).ops ≤ 2*Cost.digits n + 20*es.length := by
  have a := ceiling_ops n x
  have b := index_ops y n
  have c := accumulate_ops es ((ceiling n x).val / (2:ℝ)^n)
  have d := accumulate_ops es ((index y n).val / (2:ℝ)^n)
  simp only [record,Scalar.bind,branch,reg,pow2,div,Cost.digits]
  split <;> simp only <;> omega

variable {J : Type} [Fintype J] {P : Input J} {p : J → Law (Fin P.mesh)} {t : ℕ}
    (s : Bands.Memory P p t) (a : Evaluator P)

def inspect (z : J → ℝ) :=
  let n := bits (Fintype.card J) (P.τ₀/4)
  (physical s z).bind fun x =>
    (chooseGrid n x).bind fun u =>
      let y := a.read n u
      (Scalar.sum univ fun j =>
        ((((reg 1).sub (reg P.γ)).mul (reg (y j))).sub (reg (x j))).abs).bind fun v =>
          reg (u,v)

theorem inspect_eq {z : J → ℝ} (hz : InCube z) :
    (inspect s a z).val =
      (roundTo (bits (Fintype.card J) (P.τ₀/4)) (One.physical p z),
        dist₁ (a.value (P.τ₀/4) (One.physical p z)) (One.physical p z)) := by
  simp only [inspect,Scalar.bind,reg,physical_eq,clip_id hz,s.read_eq hz,
    grid_eq _ (phys_cube p hz)]
  rfl

variable [Nonempty J]
theorem inspect_ops (z : J → ℝ) :
    (inspect s a z).ops ≤ Cost.point (Fintype.card J) t P.depth := by
  let n := bits (Fintype.card J) (P.τ₀/4)
  have h := physical_ops s z
  have g := grid_ops n (physical s z).val
  simp only [inspect,Scalar.bind,Scalar.sum,Scalar.abs,mul,sub,reg,
    sum_const,card_univ,smul_eq_mul]
  unfold n at g
  unfold Cost.point Cost.rank Cost.digits Input.depth
  simp only [Nat.mul_add,Nat.mul_succ] at h g ⊢
  ring_nf at h g ⊢
  omega

variable [DecidableEq J] (b : Round P.discounted p P.τ₀)

def refresh := table fun j =>
  (go (s.es j) (1/2) (1/2) (b.c.z (b.l j) j)).bind fun x =>
    (go (s.es j) (1/2) (1/2) (b.c.z (b.r j) j)).bind fun y =>
      record P.levels (s.es j) x y

theorem refresh_eq : (refresh s b).val = (s.update b).es := by
  funext j
  simp only [refresh,table,Scalar.bind,go_eq]
  have ok (i : b.c.A) : InCube (s.read (b.c.z i)) := by
    rw [s.read_eq (b.spec.cube i)]
    exact phys_cube p (b.spec.cube i)
  exact record_eq P.levels _ (ok (b.l j) j) (ok (b.r j) j)

theorem refresh_ops : (refresh s b).ops ≤
    Fintype.card J * (4*Cost.rank t + 2*Cost.digits P.levels) := by
  apply table_ops
  intro j
  let u := go (s.es j) (1/2) (1/2) (b.c.z (b.l j) j)
  let v := go (s.es j) (1/2) (1/2) (b.c.z (b.r j) j)
  have a := go_ops (s.es j) (1/2) (1/2) (b.c.z (b.l j) j)
  have d := go_ops (s.es j) (1/2) (1/2) (b.c.z (b.r j) j)
  have g := record_ops P.levels (s.es j) u.val v.val
  rw [s.size] at a d g
  unfold u v at g
  simp only [Scalar.bind,Cost.rank]
  omega

def updated : Bands.Memory P b.update (t+1) where
  es := (refresh s b).val
  size := by rw [refresh_eq];exact (s.update b).size
  models := by rw [refresh_eq];exact (s.update b).models

end Counting
end FixedPoint.One
