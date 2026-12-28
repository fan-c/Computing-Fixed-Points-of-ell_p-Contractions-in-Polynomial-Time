import FixedPoint.RationalScale

noncomputable section
open Real
namespace FixedPoint.RatGame.Design
open View
variable {J : Type} [Fintype J] [Nonempty J] (P : Data J)

open Draft (Shape coarseCount)
def S := Fintype.card (shape P).Key
def width := 1+(P.Mbits:ℝ)
def L := ⌈96*(Fintype.card J:ℝ)^3*S P*width P⌉₊
def V := 192*(Fintype.card J:ℝ)^2*L P
def R := 2^depth (V P) (P.p-1)

theorem lower :
    1 ≤ (S P:ℝ) ∧ 1 ≤ width P ∧ 96*(Fintype.card J:ℝ) ≤ L P := by
  have hs : 1 ≤ (S P:ℝ) := by exact_mod_cast (Fintype.card_pos (α := (shape P).Key))
  have d := Problem.d_one (J := J)
  have hw : 1 ≤ width P := le_add_of_nonneg_right (by positivity)
  refine ⟨hs,hw,le_trans ?_ (Nat.le_ceil _)⟩
  have z : (Fintype.card J:ℝ) ≤ (Fintype.card J:ℝ)^3 := le_self_pow₀ d (by decide)
  apply le_trans _ (le_mul_of_one_le_right (by positivity) hw)
  apply le_trans _ (le_mul_of_one_le_right (by positivity) hs)
  gcongr

theorem factor : 2 ≤ (R P:ℝ) ∧ 192*(Fintype.card J:ℝ)^2 * L P ≤ (R P:ℝ)^(P.p-1) := by
  have d := Problem.d_one (J := J)
  have l : 1 ≤ (L P:ℝ) := by linarith [(lower P).2.2]
  have a : 1 < 192*(Fintype.card J:ℝ)^2 * L P :=
    (show 1 < 192*(Fintype.card J:ℝ)^2 by nlinarith).trans_le
      (le_mul_of_one_le_right (by positivity) l)
  have r := sub_pos.mpr P.hp
  have v : V P ≤ (R P:ℝ)^(P.p-1) := by
    simpa only [R,V,Nat.cast_pow,Nat.cast_ofNat] using (dyadic a r).1
  have g : 1 < (R P:ℝ) := by
    by_contra! e
    exact a.not_ge (v.trans (Real.rpow_le_one (by positivity) e r.le))
  have f : 1 < R P := by exact_mod_cast g
  exact ⟨by exact_mod_cast (show 2 ≤ R P by omega),v⟩

theorem Rpos : 0 < (R P:ℝ) := by linarith [(factor P).1]
theorem Lpos : 0 < (L P:ℝ) := by linarith [(lower P).2.2,Problem.d_one (J := J)]

def scale : Scale (P.p-1) P.z where
  shape := shape P
  N := L P*R P
  pos := Nat.mul_pos (by exact_mod_cast Lpos P) (by exact_mod_cast Rpos P)
  many := by
    have l : 1 ≤ L P := Nat.succ_le_of_lt (by exact_mod_cast Lpos P)
    have r : 2 ≤ R P := by exact_mod_cast (factor P).1
    exact r.trans (Nat.le_mul_of_pos_left _ l)
  ρ := 1/(R P:ℝ)
  small := one_div_pos.mpr (Rpos P)
  half := one_div_le_one_div_of_le (by norm_num) (factor P).1
  t := P.t
  ht := P.tp
  le := P.tu
  m := P.Mbits
  dyadic := rfl
  tiny := P.threshold

theorem enough : Enough (scale P) := by
  have h := Rpos P
  have g := Lpos P
  have d := Problem.d_one (J := J)
  change 16*(1/(R P:ℝ))^P.p ≤ 1/(12*Fintype.card J*((Fintype.card J:ℝ)*(↑(L P*R P:ℕ))))
  rw [Nat.cast_mul,one_div,inv_rpow h.le,← div_eq_mul_inv,
    div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  have u : (R P:ℝ)^P.p = (R P:ℝ)^(P.p-1)*R P := by
    rw [← rpow_add_one h.ne',sub_add_cancel]
  rw [u]
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right (factor P).2 h.le)

theorem mark_size :
    (Fintype.card (scale P).Mark:ℝ) ≤ 4 * (R P:ℝ) * width P := by
  have hp := (scale P).small
  have he := (scale P).budget
  unfold coarseCount at he
  apply (Nat.cast_le.mpr he).trans
  refine (Nat.floor_le (mul_nonneg (div_nonneg (by norm_num) hp.le)
    (show 0 ≤ 1+log (1/((scale P).t^(P.p-1)))/(P.p-1) from ?_))).trans ?_
  · exact add_nonneg zero_le_one (div_nonneg (Real.log_nonneg
      ((one_le_div (rpow_pos_of_pos (scale P).ht _)).mpr
      (rpow_le_one (scale P).ht.le (scale P).le (sub_pos.mpr P.hp).le))) (sub_pos.mpr P.hp).le)
  change 4/(1/(R P:ℝ))*(1+log (1/(P.t^(P.p-1)))/(P.p-1)) ≤ _
  have r := sub_pos.mpr P.hp
  rw [div_div_eq_mul_div,div_one,one_div,log_inv,log_rpow P.tp,← mul_neg,
    mul_comm (P.p-1), mul_div_cancel_right₀ _ r.ne']
  unfold width Data.t
  rw [log_pow,one_div,log_inv]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  linarith [mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2))
    (Nat.cast_nonneg (α := ℝ) P.Mbits)]

theorem budget : Budget (scale P) := by
  let d := (Fintype.card J:ℝ)
  let n := (Fintype.card (scale P).Mark:ℝ)
  have hd : 1 ≤ d := Problem.d_one (J := J)
  have a := Rpos P
  have l := Lpos P
  have hr : 1 ≤ (R P:ℝ) := by linarith [(factor P).1]
  have ll : 96*d^3*S P*width P ≤ L P := Nat.le_ceil _
  have ll' := mul_le_mul_of_nonneg_right ll a.le
  have u := mul_le_mul_of_nonneg_left (show n ≤ 4*(R P:ℝ)*width P from mark_size P)
    (show 0 ≤ 24*d^3*S P by positivity)
  have small : 96*d ≤ (L P:ℝ)*R P := (lower P).2.2.trans (le_mul_of_one_le_right l.le hr)
  have dim_eq : (dim (scale P):ℝ) = d*2*(d*(n*S P)) := by
    simp only [dim,Key,Hyp,Coord,S,Fintype.card_prod,Fintype.card_bool,Nat.cast_mul,Nat.cast_ofNat]
    rfl
  unfold Budget
  rw [dim_eq]
  change d*((d*2*(d*(n*S P))+2)*(1/(↑(L P*R P:ℕ):ℝ))) ≤ _
  rw [Nat.cast_mul,← mul_assoc,← mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity)
    (by norm_num : (0:ℝ) < 8)]
  linarith

end FixedPoint.RatGame.Design
