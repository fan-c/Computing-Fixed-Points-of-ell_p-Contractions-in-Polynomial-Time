import Machine.BitMarks

noncomputable section
open Finset Real
namespace FixedPoint.Bits.Game
open RatGame RatGame.Design Tariff.Finite RatGame.View.Ticket

variable {J : Type} [Fintype J] [Nonempty J] (P : Data J)
  {b : State J} {a : View b} {D C : ℝ} {w : ℕ}

def inc := H P+9
def delta := charge P+inc P*H P*H P
def stored (p : Profile) (t : ℕ) :=
  ∃ D C, Sheet p D C (inc P*t) ∧ D ≤ 2^(delta P*t)

theorem magnitude :
    (Fintype.card J:ℝ) ≤ 2^H P ∧ 16*(Fintype.card J:ℝ)^2/P.μ ≤ 2^H P := by
  have h := fits P
  have d := Problem.d_one (J:=J)
  have u := P.mu_pos
  have e := (Real.logb_le_iff_le_rpow (by norm_num : (1:ℝ)<2)
    (by positivity : 0 < 16*(Fintype.card J:ℝ)^2/P.μ)).mp (Nat.le_ceil _)
  rw [Real.rpow_natCast] at e
  exact ⟨(bitNat _).trans (grow (by have := h.d;unfold H;omega)),
    e.trans (grow (Nat.le_of_succ_le h.bits))⟩

theorem wage : Whole (2*rate J) ∧ 0 < 2*rate J ∧ 2*rate J ≤ 2^inc P := by
  have r : 0 < rate J := rate_pos
  refine ⟨int2.mul ((show Whole 64 from ⟨64,by norm_num⟩).mul (intN _)),by positivity,?_⟩
  unfold inc rate
  rw [pow_add]
  linarith [(magnitude P).1,Problem.d_one (J:=J)]

variable [DecidableEq J]
def factor (t : a.Ticket (scale P)) (j : J) (x : ℝ) :=
  2*rate J*(1+t.prize j x/2)

theorem factor_ok (t : a.Ticket (scale P)) (j : J) (x : ℝ) :
    Whole (factor P t j x) ∧ 0 < factor P t j x ∧ factor P t j x ≤ 2^inc P := by
  have r : 0 < rate J := rate_pos
  have e : factor P t j x = 2*rate J + (⌈rate J*t.reward j x⌉₊:ℝ) := by
    unfold factor prize
    field_simp
  rw [e]
  refine ⟨(wage P).1.add (intN _),by positivity,?_⟩
  have h := (Nat.ceil_lt_add_one (mul_nonneg r.le (t.nonneg j x))).le
  have k := mul_le_mul_of_nonneg_left (t.reward_bound j x) r.le
  have d := Problem.d_one (J:=J)
  have b : 64*(Fintype.card J:ℝ)*(4/P.μ) ≤ 16*(2:ℝ)^H P := by
    apply le_trans _ (mul_le_mul_of_nonneg_left (magnitude P).2 (by norm_num))
    rw [← mul_div_assoc,← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by nlinarith) P.mu_pos.le
  unfold inc
  rw [pow_add]
  unfold rate at *
  linarith [(magnitude P).1]

theorem push (t : a.Ticket (scale P)) {i : ℕ} (hi : i ≤ H P) (j : J)
    (size : (a.axis j).n ≤ H P) (u : stored P (a.axis j) i) :
    stored P (t.fixed_push j) (i+1) := by
  obtain ⟨D,C,g,h⟩ := u
  let B := base P * massKeys (a.axis j) C
  obtain ⟨bi,bp,bh⟩ := base_scale P
  obtain ⟨ci,cp,ch⟩ := g.product
  have bound : B ≤ 2^delta P := by
    unfold B delta;rw [pow_add]
    exact mul_le_mul bh (ch.trans (grow
      (Nat.mul_le_mul (Nat.mul_le_mul_left _ hi) size))) cp.le (by positivity)
  refine ⟨extend P (a.axis j) D C,C*(2*rate J),?_,?_⟩
  · rw [Nat.mul_succ]
    refine ⟨(g.whole.mul bi).mul ci,mul_pos (mul_pos g.pos bp) cp,?_,?_,
      g.base.mul (wage P).1,mul_pos g.cp (wage P).2.1,?_,?_,?_,?_⟩
    · intro x hx
      rcases mem_union.mp hx with e|e
      · exact ((g.knots _ e).extend bi).extend ci
      · exact (keys P g e).1
    · intro x hx
      rcases mem_union.mp hx with e|e
      · exact g.unit _ e
      · exact (keys P g e).2
    · rw [pow_add]
      exact mul_le_mul g.scale (wage P).2.2 (wage P).2.1.le (by positivity)
    · intro x
      exact (g.weights x).mul (show On (2*rate J) (1+t.prize j x/2)
        from (factor_ok P t j x).1)
    · intro x
      change 0 < C*_*((a.axis j).f x*(1+t.prize j x/2))
      rw [mul_mul_mul_comm]
      exact mul_pos (g.active x) (factor_ok P t j x).2.1
    · intro x
      change C*_*((a.axis j).f x*(1+t.prize j x/2)) ≤ _
      rw [mul_mul_mul_comm,pow_add]
      exact mul_le_mul (g.bound x) (factor_ok P t j x).2.2 (factor_ok P t j x).2.1.le
        (by positivity)
  · unfold extend
    rw [mul_assoc,Nat.mul_succ,pow_add]
    exact mul_le_mul h bound (mul_pos bp cp).le (by positivity)

variable {P}
def Ready {n : ℕ} (z : Bank (scale P) n) := ∀ j, stored P (z.axis j) (P.rounds-n)

theorem ready (P : Data J) : Ready (Bank.start (scale P)) := by
  intro j;unfold stored;rw [Nat.sub_self,mul_zero,mul_zero];exact ⟨1,1,first,by simp⟩

variable {n : ℕ} {z : Bank (scale P) (n+1)}
theorem Ready.next (u : Ready z) (hn : n+1 ≤ P.rounds) (t : z.view.Ticket (scale P)) :
    Ready (z.fixedAdvance hn (slack P) t) := by
  intro j
  have f := fits P
  have c := Nat.mul_le_mul_right (3*((scale P).N+1)+1) (Nat.sub_le P.rounds (n+1))
  have g := (z.size j).trans c
  rw [show P.rounds-n=P.rounds-(n+1)+1 by omega]
  apply push P t ((Nat.sub_le _ _).trans f.ticks) j _ (u j)
  change (z.axis j).n ≤ _
  unfold H
  have := f.knots
  have := (z.axis j).size
  omega

end FixedPoint.Bits.Game
