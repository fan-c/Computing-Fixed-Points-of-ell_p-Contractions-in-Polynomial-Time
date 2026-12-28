import RationalEAH.Arithmetic

noncomputable section
namespace PolyOracle.Approx
open Finset


variable {a : Wire} {x : ℝ} {B : ℕ}

def floorRoot (d : ℕ) (q : ℚ) : ℚ := (Nat.sqrt ⌊q*(d:ℚ)^2⌋₊:ℚ)/d

theorem root_approx {d : ℕ} (hd : 0 < d) {q : ℚ} (hq : 0 ≤ q) :
    |(floorRoot d q : ℝ)-Real.sqrt q| ≤ 1/(d:ℝ) := by
  let k := ⌊q*(d:ℚ)^2⌋₊
  have pos : 0 < (d:ℝ) := by positivity
  have l : (k.sqrt:ℚ)^2 ≤ q*d^2 :=
    le_trans (by exact_mod_cast (show k.sqrt^2 ≤ k by rw [sq]; exact Nat.sqrt_le _))
      (Nat.floor_le (by positivity))
  have u : q*(d:ℚ)^2 < (k.sqrt+1:ℚ)^2 :=
    lt_of_lt_of_le (Nat.lt_floor_add_one _) (by
      exact_mod_cast (show k+1 ≤ (k.sqrt+1)^2 by rw [sq];exact Nat.lt_succ_sqrt _))
  have l' : (k.sqrt:ℝ)^2 ≤ (q:ℝ)*d^2 := by exact_mod_cast l
  have u' : (q:ℝ)*d^2 < (k.sqrt+1:ℝ)^2 := by exact_mod_cast u
  have g : (0:ℝ) ≤ q := by exact_mod_cast hq
  rw [floorRoot,Rat.cast_div,Rat.cast_natCast,Rat.cast_natCast]
  change |(k.sqrt:ℝ)/d-Real.sqrt q| ≤ _
  rw [abs_le]
  constructor
  · have t : Real.sqrt (q:ℝ) ≤ (k.sqrt+1:ℝ)/d := by
      apply Real.sqrt_le_iff.mpr
      rw [div_pow]
      exact ⟨by positivity,(le_div_iff₀ (by positivity)).mpr u'.le⟩
    rw [add_div] at t
    linarith
  · have t : (k.sqrt:ℝ)/d ≤ Real.sqrt (q:ℝ) := by
      apply (Real.le_sqrt (by positivity) g).mpr
      rw [div_pow]
      exact (div_le_iff₀ (by positivity)).mpr l'
    linarith [show 0 < 1/(d:ℝ) by positivity]

theorem raised {t y : ℝ} (h : t ≤ x) : |max t y-x| ≤ |y-x| := by
  rcases le_total t y with u|u
  · rw [max_eq_right u]
  rw [max_eq_left u,abs_of_nonpos (sub_nonpos.mpr h),abs_of_nonpos (sub_nonpos.mpr (u.trans h))]
  linarith

def root (B : ℕ) (a : Wire) := gate fun d =>
  floorRoot (2*d) (max 0 (a (2*d*B)))

theorem Names.root (h : Names a x) (p : 0 < B) (t : 0 ≤ x)
    (lower : 1/(B:ℝ) ≤ Real.sqrt x) : Names (root B a) (Real.sqrt x) := by
  apply Names.gate
  intro d hd
  let q := max 0 (a (2*d*B))
  have n : 0 ≤ q := le_max_left _ _
  have u : (0:ℝ) ≤ q := by exact_mod_cast n
  have err : |(q:ℝ)-x| ≤ 1/(2*d*(B:ℝ)) := by
    simp only [q,Rat.cast_max,Rat.cast_zero]
    exact (raised t).trans (by simpa using h (2*d*B) (by positivity))
  have v : |Real.sqrt (q:ℝ)-Real.sqrt x| ≤ 1/(2*(d:ℝ)) := by
    apply le_of_mul_le_mul_right _ (show 0 < 1/(B:ℝ) by positivity)
    calc
      _ ≤ |Real.sqrt (q:ℝ)-Real.sqrt x| * |Real.sqrt (q:ℝ)+Real.sqrt x| := by
        gcongr
        rw [abs_of_nonneg (by positivity)]
        linarith [Real.sqrt_nonneg (q:ℝ)]
      _ = |(q:ℝ)-x| := by rw [← abs_mul,mul_comm,← sq_sub_sq,Real.sq_sqrt t,Real.sq_sqrt u]
      _ ≤ _ := by rw [div_mul_div_comm,one_mul]; exact err
  refine (abs_sub_le _ (Real.sqrt (q:ℝ)) _).trans
    ((add_le_add (root_approx (d:=2*d) (by omega) n) v).trans_eq ?_)
  push_cast;ring

def reciprocal (B : ℕ) (a : Wire) := gate fun d =>
  (max (1/(B:ℚ)) (a (d*B^2)))⁻¹

theorem Names.reciprocal (h : Names a x) (p : 0 < B)
    (lower : 1/(B:ℝ) ≤ x) : Names (reciprocal B a) x⁻¹ := by
  apply Names.gate
  intro d hd
  let y := max (1/(B:ℝ)) (a (d*B^2))
  have u : 0 < 1/(B:ℝ) := by positivity
  have yp := u.trans_le (le_max_left _ (a (d*B^2):ℝ))
  have xp := u.trans_le lower
  simp only [Rat.cast_inv,Rat.cast_max,Rat.cast_div,Rat.cast_one,Rat.cast_natCast]
  change |y⁻¹-x⁻¹| ≤ _
  rw [inv_sub_inv yp.ne' xp.ne',abs_div,abs_of_pos (mul_pos yp xp),abs_sub_comm,
    div_le_iff₀ (mul_pos yp xp)]
  refine (raised lower).trans ((h (d*B^2) (by positivity)).trans ?_)
  push_cast
  rw [show 1/((d:ℝ)*B^2) = 1/d*((1/(B:ℝ))*(1/B)) by ring]
  exact mul_le_mul_of_nonneg_left (mul_le_mul (le_max_left _ _) lower u.le yp.le) (by positivity)

end PolyOracle.Approx
