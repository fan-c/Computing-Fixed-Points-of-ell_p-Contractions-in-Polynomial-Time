import FixedPoint.Minty

/-! The original non-expansive map and the constants of the manuscript.
Existence of the discounted fixed point by minimization of its residual on the cube. -/
noncomputable section
open Finset
namespace FixedPoint
variable {J : Type} [Fintype J] [Nonempty J]

structure Problem (J : Type) [Fintype J] where
  p : ℝ
  hp : 1 < p
  ε : ℝ
  hε : 0 < ε
  hε1 : ε ≤ 1
  F₀ : (J → ℝ) → (J → ℝ)
  self : ∀ x, InCube x → InCube (F₀ x)
  lip : ∀ x y, InCube x → InCube y → dp p (F₀ x) (F₀ y) ≤ dp p x y

namespace Problem
variable (P : Problem J)

def γ := P.ε / (8 * (Fintype.card J:ℝ))
def ρ := P.γ * P.ε / (1024 * (Fintype.card J:ℝ))
def F (x : J → ℝ) (j : J) := (1-P.γ) * P.F₀ x j
def G (x : J → ℝ) (j : J) := P.F x j - x j
def M := M₀ P.γ P.ε P.p
def ζ := P.M / (256 * (Fintype.card J:ℝ))
def accept (x : J → ℝ) := dp P.p (P.F x) x ≤ P.ε / 2
def close (s y : J → ℝ) := ∀ j, |y j - s j| ≤ P.ρ

theorem gamma_pos : 0 < P.γ := by
  have := P.hε
  have hd : 0 < (Fintype.card J:ℝ) := by exact_mod_cast Fintype.card_pos
  unfold γ
  positivity

theorem gamma_bound : P.γ ≤ 1 := by
  have hd : 1 ≤ (Fintype.card J:ℝ) := by exact_mod_cast Fintype.card_pos
  rw [γ, div_le_iff₀ (by linarith)]
  linarith [P.hε1]

theorem rho_pos : 0 < P.ρ := by
  have := P.hε
  have hg := P.gamma_pos
  have hd : 0 < (Fintype.card J:ℝ) := by exact_mod_cast Fintype.card_pos
  unfold ρ
  positivity

theorem M_pos : 0 < P.M := by
  have := P.hε
  have hg := P.gamma_pos
  unfold M M₀
  positivity

theorem zeta_pos : 0 < P.ζ := by
  have := P.M_pos
  have hd : 0 < (Fintype.card J:ℝ) := by exact_mod_cast Fintype.card_pos
  unfold ζ
  positivity

theorem zeta_budget : ((Fintype.card J:ℝ)+2) * P.ζ < P.M := by
  have hd : 1 ≤ (Fintype.card J:ℝ) := by exact_mod_cast Fintype.card_pos
  rw [ζ, ← mul_div_assoc, div_lt_iff₀ (by linarith)]
  nlinarith [P.M_pos, mul_le_mul_of_nonneg_right hd P.M_pos.le]

theorem maps {x} (hx : InCube x) : InCube (P.F x) := by
  intro j
  have h := P.self x hx j
  exact ⟨mul_nonneg (sub_nonneg.mpr P.gamma_bound) h.1,
    mul_le_one₀ (by linarith [P.gamma_pos]) h.1 h.2⟩

theorem G_bound {x} (hx : InCube x) (j : J) : |P.G x j| ≤ 1 := by
  obtain ⟨h₁,h₂⟩ := hx j
  obtain ⟨h₃,h₄⟩ := P.maps hx j
  unfold G
  rw [abs_le]
  constructor <;> linarith

theorem contraction {x y} (hx : InCube x) (hy : InCube y) :
    dp P.p (P.F x) (P.F y) ≤ (1-P.γ) * dp P.p x y := by
  unfold F
  have ha := sub_nonneg.mpr P.gamma_bound
  rw [dp_scale (by linarith [P.hp] : 0 < P.p) ha]
  exact mul_le_mul_of_nonneg_left (P.lip x y hx hy) ha

theorem accepted {x} (hx : InCube x) (h : P.accept x) :
    dp P.p (P.F₀ x) x ≤ P.ε := by
  have hd : 0 < (Fintype.card J:ℝ) := by exact_mod_cast Fintype.card_pos
  have hs : (Fintype.card J:ℝ) * P.γ ≤ P.ε / 8 := by unfold γ; field_simp; exact le_rfl
  exact (discount_accept P.hp P.gamma_pos.le hs (P.self x hx) h).trans (by linarith [P.hε])

theorem rejected {x s y} (hx : InCube x) (hs : InCube s) (fixed : P.F s = s)
    (h : ¬ P.accept x) (hy : P.close s y) :
    8 * P.M ≤ ∑ j, P.G x j * V (P.p-1) (y j - x j) := by
  have hd : 0 < (Fintype.card J:ℝ) := by exact_mod_cast Fintype.card_pos
  have hr : (Fintype.card J:ℝ) * P.ρ ≤ P.γ * P.ε / 1024 := by unfold ρ; field_simp; exact le_rfl
  have hcon := P.contraction hx hs
  rw [fixed] at hcon
  exact minty P.hp P.gamma_pos P.gamma_bound P.hε P.rho_pos.le hr hcon (lt_of_not_ge h) hy

theorem fixed_point : ∃ s, InCube s ∧ P.F s = s := by
  let X := Set.Icc (0 : J → ℝ) 1
  have mem : ∀ x, x ∈ X ↔ InCube x := by
    intro x
    simp [X, Set.mem_Icc, InCube, Pi.le_def, forall_and]
  have hd : 0 < (Fintype.card J:ℝ) := by exact_mod_cast Fintype.card_pos
  let f := fun x => dp P.p (P.F x) x
  have hc : ContinuousOn f X := by
    intro x hx
    rw [Metric.continuousWithinAt_iff]
    intro e he
    refine ⟨e/(2*Fintype.card J), by positivity, fun y hy hdist => ?_⟩
    have hxy : 2 * dp P.p x y < e := by
      have h₁ : dp P.p x y ≤ Fintype.card J * dist y x := by
        rw [dist_comm]
        apply dp_bound P.hp.le dist_nonneg
        exact fun j => by simpa [Real.dist_eq] using dist_le_pi_dist x y j
      rw [lt_div_iff₀ (by positivity)] at hdist
      linarith
    have hff : dp P.p (P.F x) (P.F y) ≤ dp P.p x y :=
      (P.contraction ((mem x).mp hx) ((mem y).mp hy)).trans
        (mul_le_of_le_one_left (dp_nonneg _ _ _) (by linarith [P.gamma_pos]))
    have h₁ := dp_tri P.hp.le (P.F y) (P.F x) y
    rw [dp_comm _ (P.F y) (P.F x)] at h₁
    have h₂ := dp_tri P.hp.le (P.F y) y x
    rw [dp_comm _ y x] at h₂
    rw [Real.dist_eq, abs_lt]
    dsimp [f]
    constructor <;> linarith [dp_tri P.hp.le (P.F x) x y, dp_tri P.hp.le (P.F x) (P.F y) x]
  have hne : X.Nonempty := ⟨0, (mem _).mpr (fun _ => ⟨le_rfl, zero_le_one⟩)⟩
  obtain ⟨s,hs,hmin⟩ := isCompact_Icc.exists_isMinOn hne hc
  have hs' := (mem _).mp hs
  have hfs := P.maps hs'
  have hle : dp P.p (P.F s) s ≤ dp P.p (P.F (P.F s)) (P.F s) := hmin ((mem _).mpr hfs)
  have he : dp P.p (P.F s) s = 0 := by
    by_contra h
    have hp := lt_of_le_of_ne (dp_nonneg _ _ _) (Ne.symm h)
    nlinarith [P.contraction hfs hs', mul_pos P.gamma_pos hp]
  have hp : 0 < P.p := by linarith [P.hp]
  have hsum := dp_pow hp (P.F s) s
  rw [he, Real.zero_rpow hp.ne'] at hsum
  refine ⟨s, hs', ?_⟩
  funext j
  have hj := (sum_eq_zero_iff_of_nonneg (fun i _ => Real.rpow_nonneg
    (abs_nonneg (P.F s i - s i)) P.p)).mp hsum.symm j (mem_univ _)
  exact sub_eq_zero.mp (abs_eq_zero.mp ((Real.rpow_eq_zero (abs_nonneg _) hp.ne').mp hj))

end Problem
end FixedPoint
