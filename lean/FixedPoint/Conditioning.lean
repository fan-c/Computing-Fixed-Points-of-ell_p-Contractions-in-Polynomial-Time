import FixedPoint.Recovery

/-! Remove zero-weight LP columns and factor the remaining law by hypothesis.
Every positive entry is retained. Hypotheses of zero probability use a
fallback conditional law and are never selected. -/
noncomputable section
open Finset
namespace FixedPoint
namespace Law
variable {A H : Type} [Fintype A] [Fintype H] [DecidableEq H] (μ : Law A)

abbrev Support := {i // 0 < μ.w i}

theorem sum_support (f : A → ℝ) :
    (∑ i : μ.Support, μ.w i * f i) = μ.avg f := by
  have h := Fintype.sum_subtype_add_sum_subtype (fun i => 0 < μ.w i)
    (fun i => μ.w i * f i)
  rw [sum_eq_zero (s := (univ : Finset {a // ¬ 0 < μ.w a}))
    (f := fun i => μ.w i * f i) (fun i _ => by
      dsimp only
      rw [le_antisymm (le_of_not_gt i.property) (μ.pos i),zero_mul]), add_zero] at h
  exact h

def onSupport : Law μ.Support :=
  ⟨fun i => μ.w i, fun i => μ.pos i, by simpa using μ.sum_support (fun _ => 1)⟩

theorem restrict {Q : Type} {ζ : ℝ} {u : A → Q → ℝ} (h : Recovered ζ μ u) :
    Recovered ζ μ.onSupport (fun i q => u i.val q) := by
  obtain ⟨a,ha,_⟩ := μ.exists_le (fun _ => 1)
  let m := fun i => if hi : 0 < μ.w i then (⟨i,hi⟩ : μ.Support) else ⟨a,ha⟩
  refine h.map m ?_ (fun q => ⟨q,fun i hi => by simp [m,hi]⟩)
  intro f
  rw [← μ.sum_support, avg]
  apply sum_congr rfl
  intro i _
  simp [m,i.property,onSupport]

def part (l : A → H) (h : H) (i : A) := if h = l i then μ.w i else 0

omit [Fintype H] in
theorem part_pos (l : A → H) (h : H) (i : A) : 0 ≤ μ.part l h i := by
  unfold part
  split <;> simp [μ.pos]

def marginal (l : A → H) : Law H where
  w h := ∑ i, μ.part l h i
  pos h := sum_nonneg fun i _ => μ.part_pos l h i
  total := by rw [sum_comm]; simp [part,μ.total]

def given (l : A → H) (h : H) : Law A :=
  if hp : 0 < (μ.marginal l).w h then
    ⟨fun i => μ.part l h i / (μ.marginal l).w h,
      fun i => div_nonneg (μ.part_pos l h i) hp.le,
      by rw [← sum_div]; exact div_self hp.ne'⟩
  else μ

theorem product (l : A → H) (h : H) (i : A) :
    (μ.marginal l).w h * (μ.given l h).w i = μ.part l h i := by
  unfold given
  split
  · next hp => exact mul_div_cancel₀ _ hp.ne'
  · next hp =>
    have hi : μ.part l h i ≤ (μ.marginal l).w h :=
      single_le_sum (f := μ.part l h) (fun j _ => μ.part_pos l h j) (mem_univ i)
    have hz := le_antisymm (le_of_not_gt hp) ((μ.marginal l).pos h)
    rw [hz,zero_mul]
    exact le_antisymm (μ.part_pos l h i) (hi.trans_eq hz)

theorem factor (l : A → H) (f : H × A → ℝ) :
    (joint (μ.marginal l) (μ.given l)).avg f = μ.avg (fun i => f (l i,i)) := by
  simp only [avg, joint, Fintype.sum_prod_type, product]
  rw [sum_comm]
  simp [part,ite_mul]

end Law
end FixedPoint
