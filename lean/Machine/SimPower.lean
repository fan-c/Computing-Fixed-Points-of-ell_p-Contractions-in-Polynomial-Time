import Machine.SimFinite

noncomputable section
namespace FixedPoint.Online.Proof.ScaleUp
open One One.Paper

theorem inverse_bound {e : ℝ} {n : ℕ} (h : Bits.Short n e) (pos : 0 < e) :
    1/e ≤ 2^n := by
  obtain ⟨D,_,d,⟨i,hi⟩,u,_⟩ := h
  have p : 0 < i := by exact_mod_cast (show (0:ℝ) < i by rw [← hi];exact mul_pos d pos)
  have q : (1:ℝ) ≤ i := by exact_mod_cast (show (1:ℤ) ≤ i by omega)
  rw [div_le_iff₀ pos]
  exact (q.trans_eq hi.symm).trans (mul_le_mul_of_nonneg_right u pos.le)

theorem log_cost {e : ℝ} {n : ℕ} (h : Bits.Short n e) (pos : 0 < e) :
    Real.log (1/e) ≤ n := by
  have l := Real.log_le_log (one_div_pos.mpr pos) (inverse_bound h pos)
  rw [Real.log_pow] at l
  exact l.trans (mul_le_of_le_one_right (by positivity) (by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]))

theorem signed_exp {x : Input} [NeZero x.d] (P : One.Input (Fin x.d))
    (he : (x.eps:ℝ) = P.ε) :
    (plan P).Λ ≤ 7 + 2*inputSize x + 2*digits x := by
  have h := (repr_size x).2
  rw [he] at h
  have u : (x.d:ℝ) ≤ (2:ℝ)^inputSize x := by
    have v : x.d ≤ inputSize x := by unfold inputSize;omega
    exact_mod_cast v.trans (Nat.lt_two_pow_self).le
  have a : 0 < (x.d:ℝ) := Nat.cast_pos.mpr (NeZero.pos x.d)
  rw [(budget_scale P).1,Fintype.card_fin,Nat.ceil_le,
    Real.logb_le_iff_le_rpow (by norm_num : (1:ℝ)<2)
      (by have := P.pos; positivity),Real.rpow_natCast]
  calc
    _ = 128*(x.d:ℝ)^2*(1/P.ε)^2 := by ring
    _ ≤ 128*((2:ℝ)^inputSize x)^2*((2:ℝ)^digits x)^2 := by
      have l := inverse_bound h P.pos
      have := P.pos
      gcongr
    _ = _ := by rw [pow_add,pow_add,mul_comm 2 (inputSize x),mul_comm 2 (digits x),
        pow_mul,pow_mul];norm_num

variable {α : Type} {x : α → Input} {f g : α → ℕ}

def Major (x : α → Input) (f : α → ℕ) :=
  ∃ k : ℕ, ∀ a, f a ≤ (inputSize (x a))^k

theorem large (u : Input) : 2 ≤ inputSize u := by unfold inputSize;omega

theorem Major.add (h : Major x f) (l : Major x g) : Major x (fun a => f a+g a) := by
  obtain ⟨k,h⟩ := h
  obtain ⟨j,l⟩ := l
  refine ⟨max k j+1,fun a => ?_⟩
  have p := large (x a)
  have n : 0 < inputSize (x a) := by omega
  have u := (h a).trans (Nat.pow_le_pow_right n (le_max_left k j))
  have v := (l a).trans (Nat.pow_le_pow_right n (le_max_right k j))
  rw [pow_succ]
  exact (show f a + g a ≤ inputSize (x a)^max k j*2 by omega).trans (Nat.mul_le_mul_left _ p)

theorem Major.mul (h : Major x f) (l : Major x g) : Major x (fun a => f a*g a) := by
  obtain ⟨k,h⟩ := h
  obtain ⟨j,l⟩ := l
  exact ⟨k+j,fun a => by rw [pow_add];exact Nat.mul_le_mul (h a) (l a)⟩

theorem Major.pow (h : Major x f) (n : ℕ) : Major x (fun a => (f a)^n) := by
  obtain ⟨k,h⟩ := h
  exact ⟨k*n,fun a => by rw [pow_mul];exact Nat.pow_le_pow_left (h a) _⟩

theorem Major.lower (h : Major x f) (l : ∀ a, g a ≤ f a) : Major x g := by
  obtain ⟨k,h⟩ := h
  exact ⟨k,fun a => (l a).trans (h a)⟩

theorem const (n : ℕ) : Major x (fun _ => n) :=
  ⟨n,fun a => Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (large (x a)) n)⟩

theorem length : Major x (fun a => inputSize (x a)) := ⟨1,fun _ => by simp⟩
theorem dim : Major x (fun a => (x a).d) := length.lower fun _ => by unfold inputSize;omega
theorem words : Major x (fun a => digits (x a)) := ((const 2).mul length).add (const 5)

theorem Major.cut (h : Major x f) :
    ∃ k, ∀ a, f a ≤ ceiling (x a) k := by
  obtain ⟨k,h⟩ := h
  exact ⟨k,fun a => (h a).trans (Nat.pow_le_pow_right (by have := large (x a);omega)
    (Nat.le_succ k))⟩

theorem scaled {b : α → Tariff.Size} {s : α → ℕ}
    (h : Major x (fun a => (b a).H)) (l : Major x s) (r : ℕ) :
    Major x (fun a => max (messageCap (b a)) ((Bits.scaleBand (b a) (s a) r).W 32)) := by
  have wire := (const 2).add (h.mul (h.add (const 1)))
  have width := (((h.pow 104).add l).add (const 2)).pow ((r+3)^32)
  apply (wire.add width).lower
  intro a
  change max (messageCap (b a)) (Bits.width (b a) (s a) r 32) ≤ _
  rw [Bits.explicitWidth]
  exact max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _)

end FixedPoint.Online.Proof.ScaleUp
