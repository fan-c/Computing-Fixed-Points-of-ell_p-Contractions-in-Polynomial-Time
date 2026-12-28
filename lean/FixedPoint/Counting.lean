import FixedPoint.Parameters

/-! Size bounds for the dyadic splits, independent of the maximum density.
At one depth the only geometric premise is separation of the centers. -/
noncomputable section
open Finset
namespace FixedPoint.Params

variable {C A : Type}

theorem packing (s : Finset C) (f : C → ℝ) {w a b : ℝ}
    (fit : ∀ i ∈ s, a ≤ f i ∧ f i ≤ b)
    (sep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → w ≤ |f i-f j|)
    (width : a ≤ b+w) : (s.card:ℝ)*w ≤ b-a+w := by
  classical
  induction s using Finset.strongInductionOn generalizing a with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with he | hn
    · rw [he, card_empty, Nat.cast_zero, zero_mul]; linarith
    obtain ⟨i,hi,hmin⟩ := exists_min_image s f hn
    have fit' : ∀ j ∈ s.erase i, f i+w ≤ f j ∧ f j ≤ b := by
      intro j hj
      obtain ⟨hne,hj'⟩ := mem_erase.mp hj
      have h := sep j hj' i hi hne
      rw [abs_of_nonneg (sub_nonneg.mpr (hmin j hj'))] at h
      exact ⟨by linarith, (fit j hj').2⟩
    have sub := erase_subset i s
    have ht := ih (s.erase i) (erase_ssubset hi) fit'
      (fun j hj k hk => sep j (sub hj) k (sub hk)) (by linarith [(fit i hi).2])
    rw [← card_erase_add_one hi, Nat.cast_add, Nat.cast_one]
    linarith [(fit i hi).1]

variable [Fintype C] [Fintype A]

theorem overlap (f : C → ℝ) {w B : ℝ} (hw : 0 < w) (hb : 0 ≤ B)
    (sep : ∀ i j, i ≠ j → w ≤ |f i-f j|) (x : ℝ) :
    ∑ i, flag (|x-f i| ≤ B*w/2) ≤ B+1 := by
  classical
  let s := univ.filter (fun i => |x-f i| ≤ B*w/2)
  have he : ∑ i, flag (|x-f i| ≤ B*w/2) = (s.card:ℝ) := by
    simp [flag,s, sum_boole]
  rw [he]
  have ht : ∀ i ∈ s, x-B*w/2 ≤ f i ∧ f i ≤ x+B*w/2 := by
    intro i hi
    obtain ⟨hl,hr⟩ := abs_le.mp (mem_filter.mp hi).2
    constructor <;> linarith
  have h := packing s f ht (fun i _ j _ => sep i j)
    (by linarith [mul_nonneg hb hw.le])
  exact le_of_mul_le_mul_right (by linarith) hw

theorem mass_sum (f : C → ℝ) {w B : ℝ} (hw : 0 < w) (hb : 0 ≤ B)
    (sep : ∀ i j, i ≠ j → w ≤ |f i-f j|) (μ : Law A) (u : A → ℝ) :
    ∑ i, μ.avg (fun a => flag (|u a-f i| ≤ B*w/2)) ≤ B+1 := by
  rw [← Law.sum]
  exact μ.le (fun a => overlap f hw hb sep (u a))

theorem coarse_splits (f : C → ℝ) {w B K : ℝ} (hw : 0 < w) (hb : 0 ≤ B) (hk : 0 < K)
    (sep : ∀ i j, i ≠ j → w ≤ |f i-f j|) (μ : Law A) (u : A → ℝ) (m : ℝ)
    (splitRule : ∀ i, 1/K < μ.avg (fun a => flag (|u a-f i| ≤ B*w/2)) ∨
      |m-f i| - w/2 < K*w) :
    (Fintype.card C : ℝ) ≤ (B+1)*K + 2*K+2 := by
  have count := overlap f hw (show 0 ≤ 2*K+1 by positivity) sep m
  have h : ∀ i, 1 ≤ μ.avg (fun a => flag (|u a-f i| ≤ B*w/2))*K +
      flag (|m-f i| ≤ (2*K+1)*w/2) := by
    intro i
    rcases splitRule i with hi|hi
    · exact le_add_of_le_of_nonneg ((div_lt_iff₀ hk).mp hi).le (flag_nonneg _)
    · rw [flag_yes (by linarith : |m-f i| ≤ (2*K+1)*w/2)]
      exact le_add_of_nonneg_left (mul_nonneg (μ.ge fun _ => flag_nonneg _) hk.le)
  have hh := sum_le_sum (s := univ) fun i _ => h i
  rw [sum_add_distrib, ← sum_mul, sum_const, card_univ, nsmul_eq_mul, mul_one] at hh
  linarith [mul_le_mul_of_nonneg_right (mass_sum f hw hb sep μ u) hk.le]

theorem fine_splits (f : C → ℝ) {w B N : ℝ} (hw : 0 < w) (hb : 0 ≤ B) (hn : 0 < N)
    (sep : ∀ i j, i ≠ j → w ≤ |f i-f j|) (μ : Law A) (u : A → ℝ)
    (splitRule : ∀ i, 1/N < μ.avg (fun a => flag (|u a-f i| ≤ B*w/2))) :
    (Fintype.card C : ℝ) ≤ (B+1)*N :=
  heavy_count μ (fun i a => |u a-f i| ≤ B*w/2) hn
    (fun a => overlap f hw hb sep (u a)) (fun i => (splitRule i).le)

/-- Counts of leaves from the numbers of splits at depths 0 through H-1. -/
theorem leaves {H : ℕ} {B K N : ℝ} (hH : 1 ≤ (H:ℝ)) (hb : 1 ≤ B)
    (hk : 3 ≤ K) (hn : K ≤ N) (coarse extra : Fin H → ℕ)
    (c : ∀ i, (coarse i:ℝ) ≤ (B+1)*K+2*K+2)
    (f : ∀ i, (extra i:ℝ) ≤ (B+1)*N) :
    (1 + ∑ i, (coarse i:ℝ)) ≤ 5*H*B*K ∧
    (1 + ∑ i, (coarse i:ℝ)) + ∑ i, (extra i:ℝ) ≤ 8*H*B*N := by
  have hc := sum_le_sum (s := univ) fun i _ => c i
  have hf := sum_le_sum (s := univ) fun i _ => f i
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hc hf
  have h := (add_le_add le_rfl hc).trans (coarse_size hb hH hk)
  exact ⟨h, by linarith [fine_size hb hH (by linarith : 0 ≤ K) hn]⟩

/-- Explicit nesting bound for a finite schedule. The lengths may vary by call. -/
theorem query_count {T Nc Nf : ℕ} (outer : Fin T → ℕ)
    (inner : ∀ i, Fin (outer i) → ℕ)
    (ho : ∀ i, outer i ≤ Nc) (hi : ∀ i j, inner i j ≤ Nf) :
    (∑ i, ∑ j, inner i j) ≤ T*Nc*Nf ∧ (∑ i, (1 + outer i)) ≤ T*(1+Nc) := by
  constructor
  · have hx : ∀ i, ∑ j, inner i j ≤ Nc*Nf := by
      intro i
      refine (sum_le_sum (s := univ) fun j _ => hi i j).trans ?_
      simpa using Nat.mul_le_mul_right Nf (ho i)
    simpa [mul_assoc] using sum_le_sum (s := univ) (fun i _ => hx i)
  · simpa using sum_le_sum (s := univ) (fun i _ => Nat.add_le_add_left (ho i) 1)

end FixedPoint.Params
