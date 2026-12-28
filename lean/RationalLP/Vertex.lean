import RationalLP.Width
import RationalLP.Law
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-! Direct denominator bound for determinants. One product over the entries
clears every permutation term, so the factorial affects magnitude only. -/
noncomputable section
open Finset Matrix
namespace PolyOracle.Bits
variable {I : Type} [Fintype I] {x : ℝ} {w : ℕ}

theorem Whole.lower (h : Whole x) (p : 0 < x) : 1 ≤ x := by
  obtain ⟨i,rfl⟩ := h
  have u : (0:ℤ) < i := by exact_mod_cast p
  exact_mod_cast (show (1:ℤ) ≤ i by omega)

theorem Short.magnitude (h : Short w x) : |x| ≤ 2^w := by
  obtain ⟨D,d,p,_,_,v⟩ := h
  rw [abs_mul,abs_of_pos p] at v
  exact (le_mul_of_one_le_left (abs_nonneg _) (d.lower p)).trans v

theorem sign (s : ℤˣ) : |((s:ℤ):ℝ)| = 1 := by
  rcases Int.units_eq_one_or s with h|h <;> rw [h] <;> norm_num

def volumeBits (n w : ℕ) := w*(n*n)+n*n+w*n

theorem determinant [DecidableEq I] (M : Matrix I I ℝ) (h : ∀ i j, Short w (M i j)) :
    Short (volumeBits (Fintype.card I) w) M.det := by
  let n := Fintype.card I
  have reps := h
  choose e he hp hv hd _ using reps
  let c := fun j => ∏ i, e i j
  let D := ∏ j, c j
  have ci (j) : Whole (c j) := Whole.prod _ _ fun i _ => he i j
  have pos : 0 < D := prod_pos fun j _ => prod_pos fun i _ => hp i j
  have bound : D ≤ 2^(w*(n*n)) := by
    have f (j) : c j ≤ 2^(w*n) := by
      refine (prod_le_prod (s:=univ) (fun i _ => (hp i j).le) (fun i _ => hd i j)).trans ?_
      rw [prod_const,card_univ,← pow_mul]
    refine (prod_le_prod (s:=univ) (fun j _ => (prod_pos (s:=univ) (fun i _ => hp i j)).le)
      (fun j _ => f j)).trans ?_
    rw [prod_const,card_univ,← pow_mul,mul_assoc]
  have den (i j) : On (c j) (M i j) := by
    unfold c
    rw [← mul_prod_erase univ (fun k => e k j) (mem_univ i)]
    exact (hv i j).extend (Whole.prod _ _ fun u _ => he _ _)
  have clears : On D M.det := by
    rw [det_apply']
    refine On.each _ _ ?_
    intro σ _
    rw [mul_comm]
    apply On.factor _ (show Whole ((↑(Equiv.Perm.sign σ):ℤ):ℝ) from ⟨_,rfl⟩)
    unfold On D
    rw [← prod_mul_distrib]
    exact Whole.prod _ _ fun i _ => den _ _
  have card : (n.factorial:ℝ) ≤ 2^(n*n) := by
    rw [pow_mul]
    refine le_trans ?_ (pow_le_pow_left₀ (Nat.cast_nonneg _) (bitNat n) n)
    exact_mod_cast Nat.factorial_le_pow n
  have mag : |M.det| ≤ 2^(n*n+w*n) := by
    rw [det_apply',pow_add]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _ : Equiv.Perm I, (2:ℝ)^(w*n) := by
        refine sum_le_sum fun σ _ => ?_
        rw [abs_mul,sign,one_mul,abs_prod,pow_mul]
        simpa [n] using prod_le_prod (s:=univ) (fun i _ => abs_nonneg (M (σ i) i))
          (fun i _ => (h (σ i) i).magnitude)
      _ = (n.factorial:ℝ)*2^(w*n) := by simp [Fintype.card_perm,n]
      _ ≤ _ := mul_le_mul_of_nonneg_right card (by positivity)
  refine ⟨D,Whole.prod _ _ fun i _ => ci i,pos,clears,bound.trans (grow (by unfold volumeBits n;omega)),?_⟩
  unfold volumeBits
  rw [add_assoc,pow_add,abs_mul,abs_of_pos pos]
  exact mul_le_mul bound mag (abs_nonneg _) (by positivity)

theorem cramer [DecidableEq I] (M : Matrix I I ℝ) (h : ∀ i j, Short w (M i j))
    (inj : Function.Injective M.mulVec) (x : I → ℝ) (e : M *ᵥ x = 1) (i : I) :
    Short (2*volumeBits (Fintype.card I) w) (x i) := by
  have nz := ((M.isUnit_iff_isUnit_det).mp (mulVec_injective_iff_isUnit.mp inj)).ne_zero
  have u : M.det • x = M.cramer 1 := inj (by rw [Matrix.mulVec_smul,e,mulVec_cramer])
  have r : x i = (M.updateCol i 1).det / M.det := by
    rw [eq_div_iff nz,← cramer_apply,← u,Pi.smul_apply,smul_eq_mul,mul_comm]
  rw [r,two_mul]
  refine (determinant _ (w:=w) ?_).div (determinant M h)
  intro k j
  by_cases y : j = i
  · subst j;simpa using (one.up (Nat.zero_le w))
  · simpa [Matrix.updateCol_ne y] using h k j


end PolyOracle.Bits

open Finset Matrix
namespace PolyOracle.Bits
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

end PolyOracle.Bits
