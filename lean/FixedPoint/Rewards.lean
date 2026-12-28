import FixedPoint.Outer

/-! From a conditional outer law to the two reward guarantees. The finite types
A can index atoms of any common refinement of the step functions on an axis. -/
noncomputable section
open Finset
namespace FixedPoint
variable {J E B A : Type} [Fintype J] [Fintype E] [Fintype B] [Fintype A]

def flag (P : Prop) : ℝ := by classical exact if P then 1 else 0
theorem flag_nonneg (P : Prop) : 0 ≤ flag P := by unfold flag; split <;> norm_num
theorem flag_yes {P : Prop} (h : P) : flag P = 1 := by simp [flag, h]
theorem flag_no {P : Prop} (h : ¬ P) : flag P = 0 := by simp [flag, h]

def Z (op : J → A → Prop) (win : B → J → A → Prop) (j : J) (a : A) :=
  op j a ∨ ∃ b, win b j a

theorem union_cost (w : J → Law A) (op : J → A → Prop) (win : B → J → A → Prop)
    {q : ℝ} (half : ∑ j, (w j).avg (fun u => flag (op j u)) ≤ 1/2)
    (fine : ∀ b j, (w j).avg (fun u => flag (win b j u)) ≤ q) :
    ∑ j, (w j).avg (fun u => flag (Z op win j u)) ≤
      1/2 + Fintype.card J * (Fintype.card B * q) := by
  have h : ∀ j u, flag (Z op win j u) ≤ flag (op j u) + ∑ b, flag (win b j u) := by
    intro j u
    have hs := sum_nonneg (s := univ) (fun b _ => flag_nonneg (win b j u))
    by_cases h : Z op win j u
    · rw [flag_yes h]
      rcases h with h | ⟨b, hb⟩
      · rw [flag_yes h]; linarith
      · have hb' := single_le_sum (s := univ) (f := fun i => flag (win i j u))
          (fun i _ => flag_nonneg (win i j u)) (mem_univ b)
        simp only [flag_yes hb] at hb'
        linarith [flag_nonneg (op j u)]
    · rw [flag_no h]; exact add_nonneg (flag_nonneg _) hs
  refine (sum_le_sum (s := univ) fun j _ => (w j).mono (h j)).trans ?_
  simp only [Law.add, Law.sum, sum_add_distrib]
  apply add_le_add half
  refine (sum_le_sum (s := univ) (fun j _ =>
    sum_le_sum (s := univ) (fun b _ => fine b j))).trans_eq ?_
  simp

structure Valid (w : J → Law A) (N : (J → A) → Prop) (R : J → A → ℝ) : Prop where
  nonneg : ∀ j u, 0 ≤ R j u
  cover : ∀ y, N y → 1 ≤ ∑ j, R j (y j)
  cost : ∑ j, (w j).avg (R j) ≤ 3 / 4

def rewards (μ : Law B) (c : B → J → E → ℝ) (α : J → E → ℝ)
    (err : J → E → A → ℝ) (bad : J → A → Prop) (M m : ℝ) (j : J) (u : A) : ℝ :=
  flag (bad j u) + Ej μ c err j u / (M + m * μ.avg (fun b => D (c b) α))

theorem localize (μ : Law B) (w : J → Law A) (N : (J → A) → Prop)
    (c : B → J → E → ℝ) (α : J → E → ℝ)
    (T Q : (J → A) → J → E → ℝ) (err : J → E → A → ℝ)
    (bad : J → A → Prop) {M ζ κ m : ℝ}
    (hM : 0 < M) (hz : 0 ≤ ζ) (hs : (Fintype.card J + 2 : ℝ) * ζ < M)
    (hm : 0 ≤ m) (hα : ∀ j e, 0 ≤ α j e)
    (mass : ∀ b j, ∑ e, |c b j e| ≤ 1)
    (bd : ∀ y, N y → (∀ j, ¬bad j (y j)) → ∀ b, 7*M ≤ pairing (c b) (T y))
    (game : ∀ y, N y → (∀ j, ¬bad j (y j)) →
      μ.avg (fun b => pairing (c b) (Q y) + m * D (c b) α) ≤ 2 * ζ)
    (point : ∀ y j e, |T y j e - Q y j e| ≤ ζ + err j e (y j))
    (he : ∀ j e u, 0 ≤ err j e u)
    (hav : ∀ j e, (w j).avg (err j e) ≤ κ * α j e)
    (hZ : ∑ j, (w j).avg (fun u => flag (bad j u)) ≤ 1/2 + 1/8)
    (budget : κ ≤ m / 8) :
    Valid w N (rewards μ c α err bad M m) := by
  let d := μ.avg fun b => D (c b) α
  have hd : 0 ≤ d := Dbar_nonneg μ c hα
  have hden : 0 < M + m * d := by positivity
  have hE : ∀ j u, 0 ≤ Ej μ c err j u := fun j u =>
    sum_nonneg fun e _ => mul_nonneg (cbar_nonneg μ c j e) (he j e u)
  have hR : ∀ j u, 0 ≤ rewards μ c α err bad M m j u :=
    fun j u => add_nonneg (flag_nonneg _) (div_nonneg (hE j u) hden.le)
  refine ⟨hR, ?_, ?_⟩
  · intro y hy
    by_cases alive : ∀ j, ¬bad j (y j)
    · have h := discrepancy μ c α (T y) (Q y) err y hz hs mass
        (bd y hy alive) (game y hy alive) (point y)
      unfold rewards
      simp only [fun j => flag_no (alive j), zero_add, ← sum_div]
      exact (le_div_iff₀ hden).mpr (by dsimp [d]; linarith)
    · push_neg at alive
      obtain ⟨j, hj⟩ := alive
      apply le_trans _ (single_le_sum (f := fun i => rewards μ c α err bad M m i (y i))
        (fun i _ => hR i _) (mem_univ j))
      unfold rewards
      simp only [flag_yes hj]
      exact le_add_of_nonneg_right (div_nonneg (hE _ _) hden.le)
  · have ha := mean_error μ w c α err κ hav
    have hb : ∑ j, (w j).avg (Ej μ c err j) / (M + m*d) ≤ 1/8 := by
      rw [← sum_div, div_le_iff₀ hden]
      apply ha.trans
      change κ * d ≤ _
      linarith [mul_le_mul_of_nonneg_right budget hd]
    unfold rewards
    simp only [Law.add, div_eq_mul_inv, Law.right, sum_add_distrib]
    simp only [div_eq_mul_inv] at hb hZ
    dsimp [d] at hb
    linarith

end FixedPoint
