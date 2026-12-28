import Machine.BitCache

/-! Direct denominator bound for determinants. One product over the entries
clears every permutation term, so the factorial affects magnitude only. -/
noncomputable section
open Finset Matrix
namespace FixedPoint.Bits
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

end FixedPoint.Bits
