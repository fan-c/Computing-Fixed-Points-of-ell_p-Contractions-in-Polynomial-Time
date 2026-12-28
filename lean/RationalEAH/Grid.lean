import RationalEAH.Condition

noncomputable section
namespace PolyOracle.Provider
open Finset
open Matrix Ellipsoid EAH Approx
variable {n : ℕ}
variable {P : Window n} {rows : List (Row n)}
open Bits

def digits (m : ℕ) := Nat.log 2 m + 1
def word (q : ℚ) := digits q.num.natAbs + digits q.den + 3

theorem binary {m n : ℕ} (h : m ≤ 2^n) : digits m ≤ n+1 := by
  by_cases u : m = 0
  · subst m;simp [digits]
  have p := (Nat.log_lt_iff_lt_pow (by decide : 1 < 2) u).mpr
    (show m < 2^(n+1) by rw [pow_succ];have := Nat.two_pow_pos n;omega)
  unfold digits;omega

def encoded (n : ℕ) (x : ℝ) :=
  ∃ q : ℚ, (q:ℝ) = x ∧ q.num.natAbs ≤ 2^n ∧ q.den ≤ 2^n ∧ word q ≤ 2*n+5

theorem encode {x : ℝ} {n : ℕ} (a : Short n x) : encoded n x := by
  obtain ⟨D,⟨d,rfl⟩,p,⟨z,hz⟩,hd,h⟩ := a
  have dp : (0:ℤ) < d := by exact_mod_cast p
  let q := Rat.divInt z d
  have val : (q:ℝ) = x := by
    rw [show q = Rat.divInt z d from rfl,Rat.cast_divInt,div_eq_iff p.ne',mul_comm,hz]
  have v : q.num.natAbs ≤ 2^n := by
    by_cases t : z = 0
    · simp [q,t]
    have e : z.natAbs ≤ 2^n := by
      rw [hz] at h
      have c : |z| ≤ ((2^n:ℕ):ℤ) := by exact_mod_cast h
      rw [← Int.natCast_natAbs] at c;exact_mod_cast c
    exact (Nat.le_of_dvd (Int.natAbs_pos.mpr t)
      (Int.natAbs_dvd_natAbs.mpr (Rat.num_dvd _ dp.ne'))).trans e
  have u : q.den ≤ 2^n := by
    have e : d.natAbs ≤ 2^n := by
      have g : |(d:ℝ)| ≤ 2^n := by rw [abs_of_pos p];exact hd
      have u : |d| ≤ ((2^n:ℕ):ℤ) := by exact_mod_cast g
      rw [← Int.natCast_natAbs] at u;exact_mod_cast u
    have c := Int.natAbs_dvd_natAbs.mpr (Rat.den_dvd z d)
    rw [Int.natAbs_natCast] at c
    exact (Nat.le_of_dvd (Int.natAbs_pos.mpr dp.ne') c).trans e
  exact ⟨q,val,v,u,by unfold word;have := binary v;have := binary u;omega⟩


theorem den_short {w : ℕ} {q : ℚ} (h : Short w q) : q.den ≤ 2^w := by
  obtain ⟨z,e,_,b,_⟩ := encode h
  rw [Rat.cast_inj.mp e] at b
  exact b

structure DataSmall (P : Window n) (w : ℕ) : Prop where
  fee : Short w P.fee
  lo : ∀ j, Short w (P.lo j)
  hi : ∀ j, Short w (P.hi j)

def raw (P : Window n) (u : Proxy n) (j : Fin n) :=
  trim (8*scale P) (u.c j (8*scale P))

def clip (P : Window n) (u : Proxy n) (j : Fin n) :=
  min (P.hi j) (max (P.lo j) (raw P u j))

def margin (P : Window n) : ℚ := 3*(P.fee/(4*n))/2
def side (P : Window n) (u : Proxy n) :=
  Fin.find fun i => raw P u i + margin P ≤ P.lo i ∨ P.hi i + margin P ≤ raw P u i

theorem margin_eq : (margin P:ℝ) = 3*P.ν/2 := by
  simp [margin,Window.ν,tolerance]

theorem raw_ok {u : Proxy n} {e : Shape (Fin n)} (p : Good P)
    (h : Tracks u e) (j : Fin n) : |(raw P u j:ℝ) - e.c j| ≤ P.ν/4 := by
  have pos : 0 < 8*scale P := Nat.mul_pos (by decide) p.positive
  refine (abs_sub_le _ (u.c j (8*scale P):ℝ) _).trans
    ((add_le_add (trim_bound pos _) (h.vec j _ pos)).trans ?_)
  push_cast
  exact le_trans (le_of_eq (show 1/(8*(scale P:ℝ))+1/(8*(scale P:ℝ)) = (1/(scale P:ℝ))/4 by ring))
    (by gcongr; exact p.resolution)

theorem clip_ok {u : Proxy n} (p : Good P) : P.box.inside (gradient (clip P u)) := by
  intro i
  have q : (P.lo i:ℝ) ≤ P.hi i := (p.valid i).2.1
  change (P.lo i:ℝ) ≤ (clip P u i:ℝ) ∧ (clip P u i:ℝ) ≤ P.hi i
  simp only [clip,Rat.cast_min,Rat.cast_max]
  exact ⟨le_min q (le_max_left _ _),min_le_left _ _⟩

theorem close {u : Proxy n} {e : Shape (Fin n)} (p : Good P)
    (h : Tracks u e) (ok : side P u = none) : near (2*P.ν) e.c (gradient (clip P u)) := by
  intro j
  have r := Fin.find_eq_none_iff.mp ok j
  have l : (P.lo j:ℝ) < (raw P u j:ℝ) + margin P := by
    exact_mod_cast lt_of_not_ge (fun a => r (Or.inl a))
  have t : (raw P u j:ℝ) < (P.hi j:ℝ) + margin P := by
    exact_mod_cast lt_of_not_ge (fun a => r (Or.inr a))
  rw [margin_eq] at l t
  have a := abs_le.mp (raw_ok p h j)
  simp only [gradient,clip,Rat.cast_min,Rat.cast_max,abs_le]
  constructor
  · rw [le_sub_comm]
    exact (min_le_right _ _).trans (max_le (by linarith [p.gap]) (by linarith [p.gap]))
  · rw [sub_le_comm]
    exact le_min (by linarith [p.gap]) ((show e.c j - 2*P.ν ≤ (raw P u j:ℝ) by
      linarith [p.gap]).trans (le_max_right _ _))

theorem clip_short {u : Proxy n} {w : ℕ} (p : Good P) (s : DataSmall P w) (j : Fin n) :
    Short (w+n+6) (clip P u j) := by
  rcases min_choice (P.hi j) (max (P.lo j) (raw P u j)) with e|e
  · change min _ _ = _ at e
    rw [clip,e]; exact (s.hi _).up (by omega)
  rcases max_choice (P.lo j) (raw P u j) with v|v
  · rw [clip,e,v]; exact (s.lo _).up (by omega)
  have r : clip P u j = raw P u j := e.trans v
  have pos : 0 < 8*scale P := Nat.mul_pos (by decide) p.positive
  have lim : (8*(scale P:ℝ))*2 ≤ 2^(w+n+6) := by
    have a : (P.fee.den:ℝ) ≤ 2^w := by exact_mod_cast den_short s.fee
    rw [scale,Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat,pow_add,pow_add]
    linarith [mul_le_mul (bitNat n) a (Nat.cast_nonneg _) (by positivity)]
  have t : 0 < ((8*scale P:ℕ):ℝ) := by exact_mod_cast pos
  push_cast at t
  refine ⟨(8*(scale P:ℝ)),by exact_mod_cast intN (8*scale P),t,?_,by linarith,?_⟩
  · rw [r,raw,trim,Rat.cast_div,Rat.cast_natCast]
    unfold On
    push_cast
    rw [mul_div_cancel₀ _ t.ne']
    exact ⟨_,rfl⟩
  · have a : |(clip P u j:ℝ)| ≤ 2 := abs_le.mpr
      ⟨(p.valid j).1.trans (clip_ok (u:=u) p j).1, (clip_ok (u:=u) p j).2.trans (p.valid j).2.2⟩
    rw [abs_mul,abs_of_pos t]
    exact (mul_le_mul_of_nonneg_left a t.le).trans lim

end PolyOracle.Provider
