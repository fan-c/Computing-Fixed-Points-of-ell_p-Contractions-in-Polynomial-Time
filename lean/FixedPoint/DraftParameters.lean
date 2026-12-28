import FixedPoint.DraftController

/-! The parameter choice of the ℓ_p draft, with the certified internal
ζ and a power-of-two interpolation grid. -/
noncomputable section
open Real
namespace FixedPoint.Draft.Design
open View
variable {J : Type} [Fintype J] [Nonempty J] (P : Problem J)

def h := (P.ζ/(4*P.p))^(1/P.tau)
def q := 1+1/(4*P.p)
def k := ⌈log (1/h P)/log (q P)⌉₊

theorem step : 0 < h P ∧ h P ≤ 1 ∧ 1 < q P := by
  have p : 0 < P.p := by linarith [P.hp]
  have t := P.tau_pos
  have z := P.zeta_pos
  exact ⟨by unfold h;positivity,rpow_le_one (by positivity)
    ((div_le_one (by positivity)).mpr (by linarith [P.hp,P.zeta_lt_one])) (by positivity),
    lt_add_of_pos_right _ (by positivity)⟩

def shape : Shape (P.p-1) P.ζ where
  k := k P
  n := Params.degree (P.ζ/4)
  bits := Params.degree (h P)
  h := h P
  hr := sub_pos.mpr P.hp
  hz := P.zeta_pos
  step := by
    have e := step_exact P.zeta_pos (sub_pos.mpr P.hp)
    simpa only [sub_add_cancel,Problem.tau,h] using e.le
  tail := Params.degree_ok (div_pos P.zeta_pos (by norm_num))
  cap := by
    obtain ⟨a,_,b⟩ := step P
    have e := (div_le_iff₀ (log_pos b)).mp (Nat.le_ceil (log (1/h P)/log (q P)))
    rw [← Real.log_pow] at e
    have l := (log_le_log_iff (by positivity : 0 < 1/h P)
      (pow_pos (zero_lt_one.trans b) _)).mp e
    rw [sub_add_cancel,mul_comm]
    exact (div_le_iff₀ a).mp l
  grid := by
    have e := Params.degree_ok (step P).1
    rw [div_pow,one_pow,div_le_iff₀ (by positivity)] at e
    exact e

def S := Fintype.card (shape P).Key
def width := 1+log (1/P.ζ)/(P.p-1)
def L := ⌈96*(Fintype.card J:ℝ)^3*S P*width P⌉₊
def R := ⌈(192*(Fintype.card J:ℝ)^2*L P)^(1/(P.p-1))⌉₊

theorem lower :
    1 ≤ (S P:ℝ) ∧ 1 ≤ width P ∧ 96*(Fintype.card J:ℝ) ≤ L P := by
  have hs : 1 ≤ (S P:ℝ) := by exact_mod_cast (Fintype.card_pos (α := (shape P).Key))
  have d := Problem.d_one (J := J)
  have hw : 1 ≤ width P := le_add_of_nonneg_right
    (div_nonneg (Real.log_nonneg ((one_le_div P.zeta_pos).mpr P.zeta_lt_one.le))
      (sub_pos.mpr P.hp).le)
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
  have g : 1 < (R P:ℝ) :=
    (Real.one_lt_rpow a (one_div_pos.mpr r)).trans_le (Nat.le_ceil _)
  have f : 1 < R P := by exact_mod_cast g
  have v := Real.rpow_le_rpow (by positivity : 0 ≤ (192*(Fintype.card J:ℝ)^2*L P)^(1/(P.p-1)))
    (Nat.le_ceil _) r.le
  rw [one_div,Real.rpow_inv_rpow (by positivity) r.ne'] at v
  exact ⟨by exact_mod_cast (show 2 ≤ R P by omega),by simpa only [R,one_div] using v⟩

theorem Rpos : 0 < (R P:ℝ) := by linarith [(factor P).1]
theorem Lpos : 0 < (L P:ℝ) := by linarith [(lower P).2.2,Problem.d_one (J := J)]

def scale : Scale (P.p-1) P.ζ where
  shape := shape P
  N := L P*R P
  pos := Nat.mul_pos (by exact_mod_cast Lpos P) (by exact_mod_cast Rpos P)
  ρ := 1/(R P:ℝ)
  small := one_div_pos.mpr (Rpos P)
  half := one_div_le_one_div_of_le (by norm_num) (factor P).1
  t := P.ζ^(1/(P.p-1))
  ht := rpow_pos_of_pos P.zeta_pos _
  le := rpow_le_one P.zeta_pos.le P.zeta_lt_one.le (one_div_pos.mpr (sub_pos.mpr P.hp)).le
  exact := by rw [one_div,Real.rpow_inv_rpow P.zeta_pos.le (sub_pos.mpr P.hp).ne']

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
  apply (Nat.floor_le (mul_nonneg (by positivity) (show 0 ≤ width P by linarith [(lower P).2.1]))).trans
  change 4/(1/(R P:ℝ))*width P ≤ _
  rw [div_div_eq_mul_div,div_one]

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
  change d*((d*2*(d*(n*S P))+1)*(1/(↑(L P*R P:ℕ):ℝ))) ≤ _
  rw [Nat.cast_mul,← mul_assoc,← mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity)
    (by norm_num : (0:ℝ) < 8)]
  linarith

end FixedPoint.Draft.Design
