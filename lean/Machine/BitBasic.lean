import Machine.BitDet

noncomputable section
open Finset Matrix
namespace FixedPoint.Bits
variable {I J : Type} [Fintype I] [Fintype J]

def gram (v : I → J → ℝ) : Matrix I I ℝ :=
  Matrix.of fun i k => 1 + ∑ j, v i j * v k j

theorem gram_eval (v : I → J → ℝ) (x : I → ℝ) (i : I) :
    (gram v *ᵥ x) i = (∑ k, x k) + ∑ j, v i j*(∑ k, x k * v k j) := by
  simp only [gram,mulVec,dotProduct,of_apply,add_mul,one_mul,sum_add_distrib,sum_mul,mul_sum]
  rw [sum_comm (f:=fun k j => v i j * v k j * x k)]
  congr 1
  apply sum_congr rfl
  intro j _
  exact sum_congr rfl fun k _ => by ring

theorem gram_inj {v : I → J → ℝ}
    (h : LinearIndependent ℝ (fun i => ((1:ℝ),v i))) :
    Function.Injective (gram v).mulVec := by
  have kernel (x : I → ℝ) (hx : gram v *ᵥ x = 0) : x = 0 := by
    let y := fun j => ∑ k, x k*v k j
    have e : (∑ i, x i)^2 + ∑ j, (y j)^2 = 0 := by
      calc
        _ = ∑ i, x i * ((gram v *ᵥ x) i) := by
          simp only [gram_eval,mul_add,sum_add_distrib,← sum_mul]
          rw [sq]
          congr 1
          conv => rhs;arg 2;ext i;rw [mul_sum]
          rw [sum_comm (f:=fun i j => x i * (v i j * ∑ k, x k * v k j))]
          apply sum_congr rfl
          intro j _
          rw [sq]
          conv => lhs;arg 1;unfold y
          rw [sum_mul]
          exact sum_congr rfl (fun i _ => mul_assoc _ _ _)
        _ = 0 := by simp [hx]
    have nn : 0 ≤ ∑ j, (y j)^2 := sum_nonneg fun _ _ => sq_nonneg _
    have a : ∑ i, x i = 0 := by nlinarith
    have g (j) : ∑ k, x k * v k j = 0 := by
      have u := single_le_sum (s:=univ) (f:=fun k => (y k)^2)
        (fun k _ => sq_nonneg _) (mem_univ j)
      change y j = 0
      nlinarith
    funext i
    apply Fintype.linearIndependent_iff.mp h x _ i
    apply Prod.ext
    · simpa [Prod.fst_sum] using a
    · funext j
      simpa [Prod.snd_sum,Finset.sum_apply] using g j
  intro x y e
  exact sub_eq_zero.mp (kernel (x-y) (by rw [Matrix.mulVec_sub,e,sub_self]))

def gramCost (d w : ℕ) := d*(w+w+1)+1

theorem vertex (v : I → J → ℝ) (μ : Law I) (h : μ.Basic v)
    (bal : ∀ j, μ.avg (fun i => v i j) = 0) {w : ℕ} (r : ∀ i j, Short w (v i j)) (i : I) :
    Short (2*volumeBits (Fintype.card μ.Support) (gramCost (Fintype.card J) w)) (μ.w i) := by
  classical
  by_cases p : 0 < μ.w i
  · let f := fun i : μ.Support => v i.val
    have e : gram f *ᵥ μ.onSupport.w = 1 := by
      funext k
      rw [gram_eval,μ.onSupport.total]
      have c (j) : ∑ k, μ.onSupport.w k * f k j = 0 := (μ.sum_support _).trans (bal j)
      simp [c]
    apply cramer (gram f) _ (gram_inj h) μ.onSupport.w e (⟨i,p⟩ : μ.Support)
    intro k l
    have z := Short.sum (n:=w+w) univ (fun j => f k j*f l j)
      (fun j _ => (r _ j).mul (r _ j))
    rw [card_univ] at z
    simpa [gramCost,gram] using one.add z
  · rw [le_antisymm (not_lt.mp p) (μ.pos i)]
    exact zero.up (Nat.zero_le _)

theorem cramer_size (b : Tariff.Size) (s r : ℕ) :
    Tariff.Signed.Tape.BasicSize (scaleBand b s r) := by
  intro I K _ _ v μ m d h bal z i
  apply (vertex v μ h bal z i).up
  let w := width b s r 4
  let n := Fintype.card μ.Support
  let a := gramCost (Fintype.card K) w
  have pos : 1 ≤ w := by have := basis b s r 4;unfold w;omega
  have dim : n ≤ b.H := (Fintype.card_subtype_le _).trans m
  have hp : 1 ≤ b.H := b.pos
  have big : 18*b.H^3 ≤ w := by
    have := b.pad 3
    have := b.grow (by decide : 3+1 ≤ 104)
    have := basis b s r 4
    unfold w;omega
  have l : a ≤ 4*b.H*w := by
    unfold a gramCost
    have y := Nat.mul_le_mul d (show w+w+1 ≤ 3*w by omega)
    nlinarith
  have h₁ : a * (n*n) ≤ 4*b.H*w*(b.H*b.H) := Nat.mul_le_mul l (Nat.mul_le_mul dim dim)
  have h₂ : n*n ≤ 1*b.H*w*(b.H*b.H) :=
    le_trans (Nat.mul_le_mul dim dim) (Nat.le_mul_of_pos_left _ (by positivity))
  have h₃ : a*n ≤ 4*b.H*w*(b.H*b.H) :=
    Nat.mul_le_mul l (dim.trans (Nat.le_mul_of_pos_left _ b.pos))
  change 2*volumeBits n a ≤ w^(r+3)
  refine le_trans ?_ (Nat.pow_le_pow_right pos (by omega : 2 ≤ r+3))
  unfold volumeBits
  nlinarith [Nat.mul_le_mul_right w big]

end FixedPoint.Bits
