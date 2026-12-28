import FixedPoint.RationalPower
import FixedPoint.RationalBang
import FixedPoint.DraftRate

noncomputable section
open Finset Real
namespace FixedPoint.RatGame

def margin₀ {J : Type} [Fintype J] (A : Problem J) :=
  A.γ/2 * (A.ε/8)^⌈A.p⌉₊
def tolerance {J : Type} [Fintype J] (A : Problem J) :=
  margin₀ A / (8 * Fintype.card J)

structure Data (J : Type) [Fintype J] extends Problem J where
  O : (J → ℝ) → J → ℝ
  cube : ∀ x, InCube x → InCube (O x)
  err : ∀ x, InCube x → dp p (O x) (F₀ x) ≤ tolerance toProblem

def precise {J : Type} [Fintype J] [Nonempty J] (A : Problem J) : Data J :=
  ⟨A,A.F₀,A.self,fun x _ => by
    have := A.gamma_pos
    have := A.hε
    have hp : 0 < A.p := by linarith [A.hp]
    simp only [dp,sub_self,abs_zero,Real.zero_rpow hp.ne',sum_const_zero,
      Real.zero_rpow (one_div_ne_zero hp.ne')]
    unfold tolerance margin₀;positivity⟩

namespace Data
variable {J : Type} [Fintype J] [Nonempty J] (P : Data J)

def μ := margin₀ P.toProblem
def z := tolerance P.toProblem
def fee := P.z/2
def Mbits := ⌈(Params.degree (P.z/2):ℝ)/(P.p-1)⌉₊
def t := (1/2:ℝ)^P.Mbits
def power := pw (P.p-1) P.Mbits
def H (x : J → ℝ) (j : J) := (1-P.γ)*P.O x j
def residual (x : J → ℝ) (j : J) := P.H x j-x j
def score (u : ℝ) := u * P.power u
def test (x : J → ℝ) :=
  (∑ j, P.score |P.residual x j|) ≤ (if P.p-1 = (⌊P.p-1⌋₊:ℝ) then (1:ℝ) else 3/4) * P.score (P.ε/2)

omit [Nonempty J] in
theorem pp : 0 < P.p := lt_trans zero_lt_one P.hp

theorem mu_pos : 0 < P.μ := by
  have := P.gamma_pos
  have := P.hε
  unfold μ margin₀;positivity

theorem z_pos : 0 < P.z :=
  div_pos P.mu_pos (by positivity)

theorem dz : (Fintype.card J:ℝ)*P.z = P.μ/8 := by
  have d := Problem.d_one (J := J)
  unfold z tolerance μ
  field_simp

theorem mu_le : P.μ ≤ P.γ/2*(P.ε/8)^P.p := by
  have hp := P.hε
  exact mul_le_mul_of_nonneg_left (by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge (by positivity) (by linarith [P.hε1]) (Nat.le_ceil _))
    (half_pos P.gamma_pos).le

theorem mu_small : P.μ ≤ P.γ*P.ε/16 := by
  have c : (P.ε/8)^P.p ≤ P.ε/8 := by
    have e := P.hε
    exact (Real.rpow_le_rpow_of_exponent_ge (by positivity) (by linarith [P.hε1])
      P.hp.le).trans_eq (Real.rpow_one _)
  linarith [P.mu_le,mul_le_mul_of_nonneg_left c P.gamma_pos.le]

theorem z_le : P.z ≤ P.γ*P.ε/128 := by
  have e := mul_le_mul_of_nonneg_right (Problem.d_one (J := J)) P.z_pos.le
  linarith [P.dz,P.mu_small]

theorem z_small : P.z ≤ P.ε/128 := by
  linarith [P.z_le,mul_le_of_le_one_left P.hε.le P.gamma_bound]

theorem fp : 0 < P.fee := half_pos P.z_pos
theorem fs : P.fee ≤ 1 := by unfold fee;linarith [P.z_small,P.hε1]

theorem threshold : P.t^(P.p-1) ≤ P.z/2 := by
  have hr := sub_pos.mpr P.hp
  apply le_trans _ (Params.degree_ok (half_pos P.z_pos))
  rw [t,← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 1/2),← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num)
    ((div_le_iff₀ hr).mp (Nat.le_ceil _))

omit [Nonempty J] in
theorem tp : 0 < P.t := by unfold t;positivity
omit [Nonempty J] in
theorem tu : P.t ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)

omit [Nonempty J] in
theorem bounds {u : ℝ} (h : u ∈ Set.Icc (0:ℝ) 1) :
    0 ≤ P.power u ∧ P.power u ≤ 9/8*u^(P.p-1) ∧ (P.t ≤ u → u^(P.p-1) ≤ P.power u) :=
  envelope (sub_pos.mpr P.hp) _ h

theorem report {x} (hx : InCube x) : InCube (P.H x) :=
  fun j => ⟨mul_nonneg (sub_nonneg.mpr P.gamma_bound) (P.cube x hx j).1,
    mul_le_one₀ (by linarith [P.gamma_pos]) (P.cube x hx j).1 (P.cube x hx j).2⟩

theorem error {x} (hx : InCube x) : dp P.p (P.H x) (P.F x) ≤ P.z := by
  unfold H Problem.F
  rw [dp_scale P.pp (sub_nonneg.mpr P.gamma_bound)]
  exact (mul_le_of_le_one_left (dp_nonneg _ _ _) (by linarith [P.gamma_pos])).trans (P.err _ hx)

theorem unit {x} (hx : InCube x) (j : J) : |P.residual x j| ≤ 1 :=
  dist_one (P.report hx j) (hx j)

end Data

end FixedPoint.RatGame
