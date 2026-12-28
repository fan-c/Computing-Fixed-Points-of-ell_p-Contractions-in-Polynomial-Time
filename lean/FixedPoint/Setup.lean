import FixedPoint.SignedOuter

/-! Ceilings and floors need no integer-part primitive. The stopping
value is mentioned in the termination proof only. Each comparison costs
one and a failed test also increments the counter. -/
noncomputable section
namespace FixedPoint.Scalar

def scanNat (test : ℕ → Prop) [DecidablePred test] (goal : ℕ)
    (threshold : ∀ n, test n ↔ goal ≤ n) (n : ℕ) : Scalar ℕ :=
  if h : test n then ⟨n,2⟩
  else
    let t := scanNat test goal threshold (n+1)
    ⟨t.val,3+t.ops⟩
termination_by goal-n
decreasing_by
  have : ¬goal ≤ n := mt (threshold n).mpr h
  omega

theorem scanNat_spec (test : ℕ → Prop) [DecidablePred test] (goal : ℕ)
    (threshold : ∀ n, test n ↔ goal ≤ n) (n : ℕ) (hn : n ≤ goal) :
    scanNat test goal threshold n = ⟨goal,3*(goal-n)+2⟩ := by
  induction hn using Nat.decreasingInduction with
  | self =>
    rw [scanNat, dif_pos ((threshold goal).mpr le_rfl)]
    simp
  | of_succ n h ih =>
    rw [scanNat,dif_neg (mt (threshold n).mp (by omega)),ih]
    dsimp only
    congr 1
    omega

def ceiling (x : ℝ) := scanNat (fun n => x ≤ (n:ℝ)) ⌈x⌉₊ (fun _ => Nat.ceil_le.symm) 0

theorem below (x : ℝ) (n : ℕ) : x < (n:ℝ)+1 ↔ ⌊x⌋₊ ≤ n := by
  constructor
  · intro h
    by_cases hx : x < 0
    · rw [Nat.floor_of_nonpos hx.le]
      omega
    have ht := (Nat.floor_le (le_of_not_gt hx)).trans_lt h
    rw [← Nat.cast_succ] at ht
    exact Nat.le_of_lt_succ (Nat.cast_lt.mp ht)
  · intro h
    exact (Nat.lt_floor_add_one x).trans_le (add_le_add_right (Nat.cast_le.mpr h) _)

def floor (x : ℝ) := scanNat (fun n => x < (n:ℝ)+1) ⌊x⌋₊ (below x) 0

theorem ceiling_eq (x : ℝ) : ceiling x = ⟨⌈x⌉₊,3*⌈x⌉₊+2⟩ := by
  unfold ceiling
  rw [scanNat_spec _ _ _ _ (Nat.zero_le _),Nat.sub_zero]

theorem floor_eq (x : ℝ) : floor x = ⟨⌊x⌋₊,3*⌊x⌋₊+2⟩ := by
  unfold floor
  rw [scanNat_spec _ _ _ _ (Nat.zero_le _),Nat.sub_zero]

end FixedPoint.Scalar

namespace FixedPoint.One.Input
open Real
variable {J : Type} [Fintype J] [Nonempty J] (P : Input J)

def cfg := P.settings (fun _ => uniform P.mesh)
def shiftLevel := Params.degree (P.cfg.β/(64*Fintype.card J*(1+log (1/P.cfg.α))))

theorem shift_eq : P.cfg.h = (1/2:ℝ)^P.shiftLevel := rfl

theorem shift_size : P.base.Fits 38 P.shiftLevel := by
  have h : P.base.Fits 38 (1/P.cfg.h) := (P.inner _).2
  refine h.weaken (by positivity) ?_
  rw [P.shift_eq,div_pow,one_pow,one_div,one_div,inv_inv]
  exact_mod_cast (Nat.lt_two_pow_self (n := P.shiftLevel)).le

def scans :=
  let d := Fintype.card J
  (Scalar.ceiling (logb 2 (1/(P.γ*P.τ₀/(32*d))))).ops +
  (Scalar.ceiling (logb 2 (1/(P.cfg.β/(64*d*(1+log (1/P.cfg.α))))))).ops +
  (Scalar.ceiling (logb 2 (1/(P.precision/(4*d))))).ops +
  (Scalar.ceiling (logb 2 (1/((P.τ₀/4)/(4*d))))).ops +
  (Scalar.floor (P.cfg.D/P.cfg.h)).ops +
  (Scalar.floor (d*log P.mesh/gain)).ops

def setup :=
  512 + 4*(P.levels + P.shiftLevel + P.depth + P.innerLimit + limit (Fintype.card J) P.mesh + 6)

theorem scans_le : P.scans + 512 ≤ P.setup := by
  simp only [scans,Scalar.ceiling_eq,Scalar.floor_eq]
  have h : ⌊P.cfg.D/P.cfg.h⌋₊ = P.innerLimit := rfl
  rw [h]
  unfold setup levels shiftLevel depth bits Params.degree limit
  omega

end FixedPoint.One.Input
