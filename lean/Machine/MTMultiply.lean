import Machine.MTAdd

namespace FixedPoint.Binary

variable {I : Type} {u : I → Tree} {a b : I → ℕ} {p q : I → Bool} {w : I → Word}


theorem sum_size (a b : ℕ) : (a+b).size ≤ max a.size b.size + 1 := by
  rw [Nat.size_le,pow_succ]
  have p : 0 < (2:ℕ) := by decide
  have h := (Nat.lt_size_self a).trans_le (Nat.pow_le_pow_right p (le_max_left _ b.size))
  have l := (Nat.lt_size_self b).trans_le (Nat.pow_le_pow_right p (le_max_right a.size _))
  omega

abbrev Triple := ℕ × ℕ × ℕ
def mulOut (x : Triple) := x.1 * x.2.1 + x.2.2
def mulStep (x : Triple) : Triple :=
  (x.1.div2,Nat.bit false x.2.1,if x.1.bodd then x.2.1+x.2.2 else x.2.2)
def mulSpace (x : Triple) := 8*(x.1.size + max x.2.1.size x.2.2.size)+5

theorem mul_stable (x : Triple) : mulOut (mulStep x) = mulOut x := by
  rcases x with ⟨a,b,c⟩
  have l := congrArg (· * b) (Nat.bodd_add_div2 a)
  simp only [mulOut,mulStep,Nat.bit]
  cases h : a.bodd <;> simp only [h,Bool.toNat_false,Bool.toNat_true,Bool.false_eq_true,if_false,if_true] at l ⊢ <;> rw [← l] <;> simp only [cond_false] <;> ring

theorem mul_smaller (x : Triple) (hx : 0 < x.1) : mulSpace (mulStep x) ≤ mulSpace x := by
  have t := size_bit_le false x.2.1
  have l := sum_size x.2.1 x.2.2
  have := Nat.size_pos.mpr hx
  simp only [mulSpace,mulStep,size_half]
  split <;> omega

theorem Has.mul (h : Has u a) (l : Has u b) : Has u (fun i => a i * b i) := by
  let pack := fun x : Triple => x
  have H := Has.ident pack
  have ht : Low (width u) (fun i => mulSpace (a i,b i,0)) := by
    simp only [mulSpace,Nat.size_zero,max_eq_left (Nat.zero_le _)]
    exact (((Low.const _ 8).mul (h.sizeLow.add l.sizeLow)).add (.const _ 5))
  refine iterate (fun i => (a i,b i,0)) pack (fun x => decide (0 < x.1)) (fun x => mulStep x)
    (fun x => x.1.size) mulSpace mulOut (h.pair (l.pair (.const _ 0))) h.sizeLow ht ?_ ?_
    (fun x => mul_smaller x (of_decide_eq_true x.property)) H.fst.pos ?_
    (fun x => mul_stable x) ?_
  · intro x
    simp only [pack,mulSpace,mass_prod]
    have := mass_nat x.1
    have := mass_nat x.2.1
    have := mass_nat x.2.2
    omega
  · rintro ⟨x,hx⟩
    have h₀ := Nat.size_pos.mpr (of_decide_eq_true hx)
    simp only [mulStep,size_half];omega
  · exact (H.fst.half.pair (((Has.const _ false).bit H.snd.fst).pair
      (H.fst.odd.ite (H.snd.fst.add H.snd.snd) H.snd.snd))).reindex Subtype.val
  · refine (H.snd.snd.reindex Subtype.val).congr fun i => ?_
    have h₀ : i.val.1 = 0 := by simpa using i.property
    simp [pack,mulOut,h₀]

end FixedPoint.Binary
