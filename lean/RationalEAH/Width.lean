import RationalEAH.Ratio

noncomputable section
namespace PolyOracle.Provider
open Finset EAH LP
open Bits

variable {n : ℕ} {P : Window n} {rows : List (Row n)}

variable (a : Dual P rows)


theorem volume_width {H w d m : ℕ} (hd : d ≤ H) (hm : m ≤ d+1)
    (h : 1024 ≤ H) (p : H ≤ w) :
    2*volumeBits m (gramCost d w) ≤ w*H^4 := by
  have ht : 1 ≤ H := by omega
  have u : 1 ≤ w := by omega
  have g : gramCost d w ≤ 4*H*w := by
    unfold gramCost
    have t := Nat.mul_le_mul hd (show w+w+1 ≤ 3*w by omega)
    have v := Nat.mul_le_mul ht u
    linarith
  have q : m ≤ 2*H := by omega
  have e : m*m ≤ 2*H*(2*H) := Nat.mul_le_mul q q
  have f : m ≤ 2*H*(2*H) := q.trans (Nat.le_mul_of_pos_right _ (by omega))
  have v : m*m ≤ 4*H*w*(2*H*(2*H)) :=
    e.trans (Nat.le_mul_of_pos_left _ (by positivity))
  have y := Nat.mul_le_mul g e
  have z := Nat.mul_le_mul g f
  have c := Nat.mul_le_mul_left (w*H^3) (show 96 ≤ H by omega)
  unfold volumeBits
  linarith

theorem normalized_width {H w m : ℕ} (hm : m ≤ H)
    (h : 1024 ≤ H) (p : H ≤ w) :
    w*H^4 + m*(w*H^4+1) ≤ w*H^6 := by
  have hn : 1 ≤ H := by omega
  have ht : 0 < w := by omega
  have t : 1 ≤ w*H^4 := Nat.mul_pos ht (pow_pos hn _)
  have u := Nat.mul_le_mul hm (show w*H^4+1 ≤ 2*(w*H^4) by omega)
  have k := Nat.mul_le_mul_left (w*H^4) hn
  have e := Nat.mul_le_mul_left (w*H^5) (show 3 ≤ H by omega)
  linarith

theorem fraction_short {H w : ℕ} (ample : 1024 ≤ H) (base : H ≤ w)
    (d : n ≤ H) (l : rows.length ≤ H)
    (short : ∀ r ∈ rows, ∀ j, Short w (r.g j)) (k : Fin rows.length) :
    Short (w*H^6) (fraction a k) := by
  have slopes (z : Indices n rows.length) (j : Fin n) : Short w (coeff rows z j) := by
    rcases z with t|t|t
    · exact short _ (List.get_mem _ _) _
    all_goals
      simp only [coeff,apply_ite Rat.cast,Rat.cast_zero,Rat.cast_one,Rat.cast_neg]
      split <;> first | exact one.up (Nat.zero_le _) | exact zero.up (Nat.zero_le _) |
        exact one.neg.up (Nat.zero_le _)
  have w (z : Indices n rows.length) : Short (w*H^4) (a.law.w z) := by
    apply (vertex _ a.law a.basic a.zero slopes z).up
    exact volume_width (by rw [Fintype.card_fin];exact d) a.basic.card ample base
  have h := Short.sum univ (fun j : Fin rows.length => a.law.w (.inl j)) (fun j _ => w _)
  rw [card_univ,Fintype.card_fin] at h
  rw [fraction_eq]
  exact ((w _).div h).up (normalized_width l ample base)

end PolyOracle.Provider
