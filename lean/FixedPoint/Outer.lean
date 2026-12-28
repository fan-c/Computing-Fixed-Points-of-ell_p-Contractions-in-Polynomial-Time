import FixedPoint.Inner

/-! Outer game. We separate the finite response law from the (possibly infinite)
    box of coefficient guesses. -/
noncomputable section
open Finset
namespace FixedPoint
variable {H J E B A : Type} [Fintype H] [Fintype J] [Fintype E] [Fintype B] [Fintype A]

/-- Choose one supported hypothesis with no division by its probability.
The supplied utility may already be averaged under the conditional law on boxes. -/
theorem condition {P : H → Type} [∀ h, Nonempty (P h)]
    (π : Law H) (U : ∀ h, P h → ℝ) {τ : ℝ}
    (game : ∀ φ : ∀ h, P h, π.avg (fun h => U h (φ h)) ≤ τ) :
    ∃ h, 0 < π.w h ∧ ∀ q : P h, U h q ≤ τ := by
  classical
  by_contra! bad
  have aux : ∀ h, ∃ q : P h, 0 < π.w h → τ < U h q := by
    intro h
    by_cases ph : 0 < π.w h
    · obtain ⟨q, hq⟩ := bad h ph
      exact ⟨q, fun _ => hq⟩
    · exact ⟨Classical.choice (inferInstance : Nonempty (P h)), fun h => False.elim (ph h)⟩
  choose φ hφ using aux
  obtain ⟨h, ph, hh⟩ := π.exists_le (fun h => U h (φ h))
  exact (hφ h ph).not_ge (hh.trans (game φ))

def D (c α : J → E → ℝ) : ℝ := ∑ j, ∑ e, |c j e| * α j e

def pool (θ : Law H) (φ : H → J → E → ℝ) (j : J) (e : E) : ℝ :=
  θ.avg fun h => φ h j e

/-- Once a box is chosen from the pooled signs, its particular certificate can be
arbitrary subject to the inward sign rule. This lemma selects a single hypothesis. -/
theorem outer_response (θ : Law H) (φ : H → J → E → ℝ)
    (c α : J → E → ℝ) (m : ℝ)
    (inward : ∀ j e, c j e * pool θ φ j e ≤ 0)
    (margin : ∀ j e, m * α j e ≤ |pool θ φ j e|) :
    ∃ h, pairing c (φ h) + m * D c α ≤ 0 := by
  obtain ⟨h, _, hh⟩ := θ.exists_le fun h => pairing c (φ h)
  have he : θ.avg (fun h => pairing c (φ h)) = pairing c (pool θ φ) := by
    simp only [pairing, Law.sum, Law.scale, pool]
  have hb : pairing c (pool θ φ) ≤ -(m * D c α) := by
    simp only [pairing, D, mul_sum, ← sum_neg_distrib]
    apply sum_le_sum
    intro j _
    apply sum_le_sum
    intro e _
    have hi := abs_of_nonpos (inward j e)
    rw [abs_mul] at hi
    linarith [mul_le_mul_of_nonneg_left (margin j e) (abs_nonneg (c j e))]
  exact ⟨h, by linarith⟩

theorem first_crossing {n : ℕ} (pos : ℕ → Prop) (a : pos 0) (b : ¬ pos n) :
    ∃ k < n, pos k ∧ ¬ pos (k+1) := by
  classical
  induction n with
  | zero => exact (b a).elim
  | succ n ih =>
    by_cases h : pos n
    · exact ⟨n, Nat.lt_succ_self _, h, b⟩
    · obtain ⟨k, hk, h'⟩ := ih h
      exact ⟨k, Nat.lt_succ_of_lt hk, h'⟩

/- Translate the chosen endpoint signs to the inward inequality. -/
omit [Fintype J] [Fintype E] in
theorem inward_of_signs (I : Cell J E) (c q : J → E → ℝ)
    (hc : ∀ j, c j (I.lo j) ≤ 0 ∧ 0 ≤ c j (I.hi j) ∧
      ∀ e, e ≠ I.lo j → e ≠ I.hi j → c j e = 0)
    (hl : ∀ j, c j (I.lo j) ≠ 0 → 0 ≤ q j (I.lo j))
    (hr : ∀ j, c j (I.hi j) ≠ 0 → q j (I.hi j) ≤ 0) :
    ∀ j e, c j e * q j e ≤ 0 := by
  intro j e
  by_cases hz : c j e = 0
  · simp [hz]
  by_cases h : e = I.lo j
  · subst e; exact mul_nonpos_of_nonpos_of_nonneg (hc j).1 (hl j hz)
  by_cases h' : e = I.hi j
  · subst e; exact mul_nonpos_of_nonneg_of_nonpos (hc j).2.1 (hr j hz)
  exact (hz ((hc j).2.2 e h h')).elim

def cbar (μ : Law B) (c : B → J → E → ℝ) (j : J) (e : E) : ℝ :=
  μ.avg fun b => |c b j e|

def Ej (μ : Law B) (c : B → J → E → ℝ) (err : J → E → A → ℝ)
    (j : J) (u : A) := ∑ e, cbar μ c j e * err j e u

theorem Dbar_eq (μ : Law B) (c : B → J → E → ℝ) (α : J → E → ℝ) :
    μ.avg (fun b => D (c b) α) = ∑ j, ∑ e, cbar μ c j e * α j e := by
  simp only [D, Law.sum, Law.right, cbar]

omit [Fintype J] [Fintype E] in
theorem cbar_nonneg (μ : Law B) (c : B → J → E → ℝ) (j : J) (e : E) :
    0 ≤ cbar μ c j e := μ.ge (fun _ => abs_nonneg _)

theorem Dbar_nonneg (μ : Law B) (c : B → J → E → ℝ) {α : J → E → ℝ}
    (hα : ∀ j e, 0 ≤ α j e) : 0 ≤ μ.avg (fun b => D (c b) α) :=
  μ.ge fun _ => sum_nonneg fun j _ => sum_nonneg fun e _ => mul_nonneg (abs_nonneg _) (hα j e)

theorem mean_error (μ : Law B) (w : J → Law A) (c : B → J → E → ℝ)
    (α : J → E → ℝ) (err : J → E → A → ℝ) (κ : ℝ)
    (hav : ∀ j e, (w j).avg (err j e) ≤ κ * α j e) :
    ∑ j, (w j).avg (Ej μ c err j) ≤ κ * μ.avg (fun b => D (c b) α) := by
  unfold Ej
  simp only [Law.sum, Law.scale, Dbar_eq, mul_sum]
  apply sum_le_sum
  intro j _
  apply sum_le_sum
  intro e _
  rw [mul_left_comm κ]
  exact mul_le_mul_of_nonneg_left (hav j e) (cbar_nonneg μ c j e)

/- The discrepancy at one candidate that survives every fine window and the
median test. The proof takes absolute values inside the expectation. -/
omit [Fintype A] in
theorem discrepancy (μ : Law B) (c : B → J → E → ℝ) (α T Q : J → E → ℝ)
    (err : J → E → A → ℝ) (y : J → A) {ζ m M : ℝ}
    (hz : 0 ≤ ζ) (hs : (Fintype.card J + 2 : ℝ) * ζ < M)
    (mass : ∀ b j, ∑ e, |c b j e| ≤ 1)
    (boundary : ∀ b, 7 * M ≤ pairing (c b) T)
    (game : μ.avg (fun b => pairing (c b) Q + m * D (c b) α) ≤ 2 * ζ)
    (approx : ∀ j e, |T j e - Q j e| ≤ ζ + err j e (y j)) :
    6 * M + m * μ.avg (fun b => D (c b) α) < ∑ j, Ej μ c err j (y j) := by
  have hx : μ.avg (fun b => pairing (c b) T) - μ.avg (fun b => pairing (c b) Q) ≤
      ∑ j, ∑ e, cbar μ c j e * (ζ + err j e (y j)) := by
    rw [← Law.sub]
    simp only [pairing, ← sum_sub_distrib, ← mul_sub, Law.sum, Law.right, cbar]
    apply sum_le_sum
    intro j _
    apply sum_le_sum
    intro e _
    rw [← Law.right, ← Law.right]
    apply Law.mono
    intro b
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (approx j e) (abs_nonneg _)
  have hc : ∑ j, ∑ e, cbar μ c j e * ζ ≤ Fintype.card J * ζ := by
    refine (sum_le_sum (g := fun _ => ζ) fun j _ => ?_).trans_eq (by simp)
    rw [← sum_mul]
    apply mul_le_of_le_one_left hz
    unfold cbar
    rw [← Law.sum]
    exact μ.le (fun b => mass b j)
  simp only [mul_add, sum_add_distrib] at hx
  rw [Law.add, Law.scale] at game
  unfold Ej
  linarith [μ.ge boundary]

end FixedPoint
