import Machine.BitScalar

/-! A scalar circuit is an expression (its shared inputs are in R).
Subexpressions, partial sums and partial powers satisfy the same cap. -/
noncomputable section
open Finset
namespace FixedPoint.Bits
open Tariff

def fits (R : Ports) (w : ℕ) := ∀ {x}, R x → Short w x
def frame (w : ℕ) : Ports := fun x => PLift (Short w x)
theorem bounded (w : ℕ) : fits (frame w) w := fun h => h.down

variable {w n m : ℕ} {b : Size} {R S : Ports} {x : ℝ} {P : Ports → Type}

theorem pw (n k t : ℕ) (a : n*k ≤ t) (c : n+2*k+1 ≤ t) :
    (n+1)^2*k ≤ (t+1)^2 := by
  calc
    _ ≤ (n*k+1)*(n+2*k+2) := by nlinarith [Nat.zero_le (2*n*k^2)]
    _ ≤ _ := by rw [sq];exact Nat.mul_le_mul (by omega) (by omega)

theorem sm (w n k : ℕ) (a : 0 < w) :
    k*(w*(n+1)^2+1) ≤ w*(k*(n+2)+1)^2 := by
  have z : k ≤ k^2 := by nlinarith
  calc
    _ ≤ k^2*(w*(n+2)^2) := Nat.mul_le_mul z (by nlinarith [Nat.zero_le (n*w)])
    _ = w*(k*(n+2))^2 := by ring
    _ ≤ _ := by gcongr;omega

theorem scalar (a : Steps b R x n) (r : fits R w) (h : b.H ≤ w) :
    Short (w*(n+1)^2) x := by
  have u : 0 < w := b.pos.trans_le h
  have large (k : ℕ) : w ≤ w*(k+1)^2 := Nat.le_mul_of_pos_right _ (by positivity)
  induction a with
  | load t => exact (r t).up (large _)
  | digit i g => exact (small (n:=i) Nat.lt_two_pow_self.le).up ((g.trans b.ample).trans (h.trans (large _)))
  | index i g => exact (small g).up (h.trans (large _))
  | @binary op _ _ n m _ _ v y => exact (v.bin y op).up (by
      nlinarith [Nat.zero_le (n*w), Nat.zero_le (m*w), Nat.zero_le (n*m*w)])
  | branch _ _ _ _ y z =>
    exact (Classical.byCases y z).up (by gcongr;omega)
  | pad _ t v => exact v.up (by gcongr)
  | sum s f _ _ v => exact (Short.sum s f v).up (sm _ _ _ u)
  | power _ d v =>
    exact (v.pow d).up (by rw [mul_assoc];exact Nat.mul_le_mul_left _ (pw _ _ _ (le_max_left _ _) (le_max_right _ _)))
  | @raised _ n m i _ _ v _ =>
    exact (v.pow i).up (by rw [mul_assoc];exact Nat.mul_le_mul_left _ (pw _ _ _ (le_max_left _ _) (by omega)))
  | rounding _ up t _ =>
    rw [(Binary.run_ok up _ _ t).1];exact (small t).up (h.trans (large _))

theorem batch (a : Batch b R n P) (r : fits R w) (h : b.H ≤ w)
    (j : ∀ {x}, Short (w*(n+1)^2) x → Nonempty (S x)) : Nonempty (P S) := by
  induction a with
  | scalar t => exact j ((scalar t r h).up (by gcongr;omega))
  | both _ _ v y =>
    exact ⟨(v (fun g => j (g.up (by gcongr;omega)))).some,
      (y (fun g => j (g.up (by gcongr;omega)))).some⟩
  | @many I ty n P _ v =>
    refine ⟨fun i => (v i fun g => j (g.up ?_)).some⟩
    haveI : Nonempty I := ⟨i⟩
    have := Nat.le_mul_of_pos_left (n+1) (Fintype.card_pos (α:=I))
    gcongr;omega
  | weaken _ f v =>
    exact ⟨f S (fun g => (j ((r g).up (Nat.le_mul_of_pos_right _ (by positivity)))).some) (v j).some⟩
  | pad _ _ v => exact v (fun g => j (g.up (by gcongr)))

end FixedPoint.Bits
