import FixedPoint.Median
import FixedPoint.Splits

/-! Parameter choices before the first round. Padding to fixed dimensions
makes the two EAH call budgets independent of the changing weights. -/
noncomputable section
open Real
namespace FixedPoint
variable {J : Type} [Fintype J] [Nonempty J]

namespace Problem
variable (P : Problem J)
def B : ℝ := ⌈4*P.p⌉₊
def S := Params.degree P.ζ
def H := Params.depth P.B (P.p-1) P.ζ
def L := 256*(Fintype.card J:ℝ)^3*P.H*P.B*P.S
def factor := Params.factor P.L (P.p-1)
def K := P.B*P.factor
def N := P.L*P.K
def nc := ⌊5*P.H*P.B*P.K⌋₊
def ne := ⌊8*P.H*P.B*P.N⌋₊

omit [Nonempty J] in
theorem B_ge : 4*P.p ≤ P.B := Nat.le_ceil _
omit [Nonempty J] in
theorem B_four : 4 ≤ P.B := by linarith [P.B_ge,P.hp]

theorem H_one : 1 ≤ (P.H:ℝ) := by
  have hb : 2 ≤ P.B := by linarith [P.B_four]
  have hh := Real.logb_le_logb_of_le (by norm_num : (1:ℝ) < 2) (by norm_num) hb
  rw [Real.logb_self_eq_one (by norm_num : (1:ℝ) < 2)] at hh
  have hz := Real.logb_nonneg (by norm_num : (1:ℝ) < 2)
    (one_le_div P.zeta_pos |>.mpr P.zeta_lt_one.le)
  exact (le_add_of_le_of_nonneg hh (div_nonneg hz (sub_nonneg.mpr P.hp.le))).trans (Nat.le_ceil _)

theorem S_one : 1 ≤ (P.S:ℝ) := by
  have hl := Real.logb_pos (by norm_num : (1:ℝ) < 2)
    ((one_lt_div P.zeta_pos).mpr P.zeta_lt_one)
  have hh : 0 < (P.S:ℝ) := hl.trans_le (Nat.le_ceil _)
  have hs : 0 < P.S := by exact_mod_cast hh
  exact_mod_cast hs

theorem L_one : 1 ≤ P.L := by
  have hd : 1 ≤ (Fintype.card J:ℝ) := by exact_mod_cast Fintype.card_pos
  exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by norm_num)
      (one_le_pow₀ hd)) P.H_one) (by linarith [P.B_four])) P.S_one

theorem K_ge : P.B ≤ P.K := by
  have hl := P.L_one
  have hp := P.hp
  have g : 0 < (P.factor:ℝ) := lt_of_lt_of_le
    (Real.rpow_pos_of_pos (show 0 < 16*P.L^2 by positivity) _) (Nat.le_ceil _)
  have hn : 0 < P.factor := by exact_mod_cast g
  exact le_mul_of_one_le_right (by linarith [P.B_four]) (by exact_mod_cast hn)

theorem K_four : 4 ≤ P.K := P.B_four.trans P.K_ge
theorem N_ge : P.K ≤ P.N := le_mul_of_one_le_left (by linarith [P.K_four]) P.L_one
theorem N_four : 4 ≤ P.N := P.K_four.trans P.N_ge
theorem ne_pos : 0 < P.ne := by
  apply Nat.le_floor
  rw [Nat.cast_one]
  exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (by norm_num) P.H_one) (by linarith [P.B_four]))
    (by linarith [P.N_four])

theorem coarse_bound : (P.nc:ℝ) ≤ 5*P.H*P.B*P.K := by
  have := P.B_four
  have := P.K_four
  apply Nat.floor_le
  positivity
theorem fine_bound : (P.ne:ℝ) ≤ 8*P.H*P.B*P.N := by
  have hb := P.B_four
  have hn := P.N_four
  apply Nat.floor_le
  positivity

def rule (t : State J) (m : J → ℝ) (j : J) (R : ℝ) (hR : P.K ≤ R) :
    Partition.Rule (Fin t.N) where
  μ := t.w j
  u := t.center.u j
  m := m j
  B := P.B
  r := P.p-1
  ζ := P.ζ
  K := P.K
  R := R
  hb := by linarith [P.B_four]
  hr := sub_pos.mpr P.hp
  hz := P.zeta_pos
  hk := by linarith [P.K_four]
  hR := hR

end Problem
open Partition
structure Partitions (P : Problem J) (t : State J) where
  m : J → ℝ
  balanced : ∀ j q, (t.w j).avg (fun u => flag (side (m j) (t.center.u j u) ≠ q)) = 1/2
  coarse : ∀ j, Chain (P.rule t m j P.K le_rfl).valid 0 1
  fine : ∀ j, Chain (P.rule t m j P.N P.N_ge).valid 0 1
  short : ∀ j, (coarse j).n ≤ P.nc
  fit : ∀ j, (fine j).n < P.ne

namespace Partitions
variable {P : Problem J} {t : State J}

theorem make (P : Problem J) (t : State J) (m : J → ℝ)
    (hm : ∀ j q, (t.w j).avg (fun u => flag (side (m j) (t.center.u j u) ≠ q)) = 1/2) :
    ∃ s : Partitions P t, s.m = m := by
  choose c hc using fun j => (P.rule t m j P.K le_rfl).build P.H_one
  choose f hf using fun j => (P.rule t m j P.N P.N_ge).build P.H_one
  refine ⟨⟨m,hm,c,f,fun j => Nat.le_floor (hc j),fun j => ?_⟩,rfl⟩
  have h : ((f j).n:ℝ) ≤ 5*P.H*P.B*P.N := hf j
  have e : 1 ≤ (P.H:ℝ)*P.B*P.N := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le P.H_one (by linarith [P.B_four])) (by linarith [P.N_four])
  apply Nat.le_floor
  rw [Nat.cast_succ]
  linarith

end Partitions
end FixedPoint
