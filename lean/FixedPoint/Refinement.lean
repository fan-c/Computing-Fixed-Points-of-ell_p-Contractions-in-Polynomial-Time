import FixedPoint.Soundness

/-! Uniform initial law on a common finite interval refinement. The hidden
neighborhood boundaries are only analysis cuts. Zero-length padding is allowed. -/
noncomputable section
open Finset
namespace FixedPoint

structure Mesh (N : ℕ) where
  cut : ℕ → ℝ
  start : cut 0 = 0
  finish : cut N = 1
  mono : Monotone cut

namespace Mesh
variable {N : ℕ} (m : Mesh N)

def massLaw : Law (Fin N) where
  w i := m.cut (i.val+1) - m.cut i.val
  pos i := sub_nonneg.mpr (m.mono (Nat.le_succ _))
  total := by
    rw [Fin.sum_univ_eq_sum_range (fun i => m.cut (i+1) - m.cut i),
      sum_range_sub, m.finish, m.start, sub_zero]

def respects (x : ℝ) := ∀ i < N, x ≤ m.cut i ∨ m.cut (i+1) ≤ x

theorem respects_cut {i : ℕ} : m.respects (m.cut i) := by
  intro j _
  rcases le_or_gt i j with hij | hij
  · exact Or.inl (m.mono hij)
  · exact Or.inr (m.mono hij)

def clamp (s ρ x : ℝ) := min (max x (s-ρ)) (s+ρ)

theorem increment {s ρ x y a : ℝ} (hxa : x ≤ a) (hay : a ≤ y)
    (hl : s-ρ ≤ x ∨ y ≤ s-ρ) (hu : s+ρ ≤ x ∨ y ≤ s+ρ) :
    clamp s ρ y - clamp s ρ x ≤ (y-x)*flag (|a-s| ≤ ρ) := by
  have hxy := hxa.trans hay
  have hh := mul_nonneg (sub_nonneg.mpr hxy) (flag_nonneg (|a-s| ≤ ρ))
  rcases hl with hl|hl
  · rcases hu with hu|hu
    · have h : s+ρ ≤ y := hu.trans hxy
      simp only [clamp, max_eq_left hl, max_eq_left (hl.trans hxy),
        min_eq_right hu, min_eq_right h, sub_self]
      exact hh
    · have h : |a-s| ≤ ρ := abs_le.mpr ⟨by linarith, by linarith⟩
      simp only [flag_yes h, mul_one, clamp, max_eq_left hl, max_eq_left (hl.trans hxy),
        min_eq_left hu, min_eq_left (hxy.trans hu), le_refl]
  · simp only [clamp, max_eq_right hl, max_eq_right (hxy.trans hl), sub_self]
    exact hh

theorem initial {s ρ : ℝ} (a : Fin N → ℝ) (hs : s ∈ Set.Icc (0:ℝ) 1)
    (hρ : 0 < ρ) (hr : ρ ≤ 1)
    (rep : ∀ i : Fin N, m.cut i.val ≤ a i ∧ a i ≤ m.cut (i.val+1))
    (hl : m.respects (s-ρ)) (hu : m.respects (s+ρ)) :
    ρ ≤ m.massLaw.avg (fun i => flag (|a i - s| ≤ ρ)) := by
  have h : ρ ≤ clamp s ρ 1 - clamp s ρ 0 := by
    unfold clamp
    simp only [min_def, max_def]
    split_ifs <;> linarith [hs.1,hs.2]
  calc
    ρ ≤ clamp s ρ (m.cut N) - clamp s ρ (m.cut 0) := by rw [m.start, m.finish]; exact h
    _ = ∑ i : Fin N, (clamp s ρ (m.cut (i.val+1)) - clamp s ρ (m.cut i.val)) := by
      rw [Fin.sum_univ_eq_sum_range (fun i => clamp s ρ (m.cut (i+1)) - clamp s ρ (m.cut i)),
          sum_range_sub (fun i => clamp s ρ (m.cut i))]
    _ ≤ _ := sum_le_sum fun i _ => increment (rep i).1 (rep i).2 (hl i i.isLt) (hu i i.isLt)

end Mesh

variable {J : Type} [Fintype J] [DecidableEq J] [Nonempty J]

omit [DecidableEq J] in
theorem Problem.rho_le (P : Problem J) : P.ρ ≤ 1 := by
  have hd : 1 ≤ (Fintype.card J:ℝ) := by exact_mod_cast Fintype.card_pos
  rw [Problem.ρ, div_le_iff₀ (by linarith)]
  linarith [mul_le_one₀ P.gamma_bound P.hε.le P.hε1]

/-- Soundness with actual interval lengths at initialization. The run supplies
only the data of the steps before acceptance. The hidden fixed point is
obtained from the non-expansiveness hypotheses, not as an input to the run. -/
theorem uniform_run {N : ℕ} (P : Problem J) (a : Atoms J (Fin N)) (mesh : J → Mesh N)
    (w : ℕ → J → Law (Fin N)) (out : ℕ → Option (J → ℝ))
    (uniform : ∀ j, w 0 j = (mesh j).massLaw)
    (rep : ∀ j (i : Fin N), (mesh j).cut i.val ≤ a.u j i ∧ a.u j i ≤ (mesh j).cut (i.val+1))
    (refines : ∀ s, InCube s → P.F s = s → ∀ j,
      (mesh j).respects (s j-P.ρ) ∧ (mesh j).respects (s j+P.ρ))
    (run : ∀ t < P.budget, (∀ i < t, out i = none) →
      LegalRound P a (w t) (w (t+1)) (out t)) :
    ∃ t < P.budget, ∃ x, out t = some x ∧ InCube x ∧ dp P.p (P.F₀ x) x ≤ P.ε := by
  refine run_soundness P a w out ?_ run
  intro s hs fix j
  rw [uniform]
  exact (mesh j).initial (a.u j) (hs j) P.rho_pos P.rho_le (rep j)
    (refines s hs fix j).1 (refines s hs fix j).2

end FixedPoint
