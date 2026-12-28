import Machine.OnlineSession

/-! A diagnostic output check using the exact same stopping tests.
No calls are made here. All scalar data come from the input, output
and earlier map packets. -/
namespace FixedPoint.Online.Check
open Finset

def lg (z : ℚ) : ℕ := if z ≤ 1 then 0 else (⌈z⌉₊-1).log2+1

theorem lg_iff {z : ℚ} (n : ℕ) : lg z ≤ n ↔ z ≤ (2:ℚ)^n := by
  unfold lg
  split
  · rename_i h
    exact iff_of_true (Nat.zero_le _) (h.trans (one_le_pow₀ (by norm_num)))
  · rename_i h
    have e : ¬ ⌈z⌉₊ ≤ 1 := by simpa [Nat.ceil_le] using h
    rw [Nat.succ_le_iff,Nat.log2_lt (by omega)]
    have u : z ≤ (2:ℚ)^n ↔ ⌈z⌉₊ ≤ 2^n := by rw [Nat.ceil_le];simp
    rw [u];omega

theorem lg_cast {z : ℚ} (hz : 0 < (z:ℝ)) :
    lg z = ⌈Real.logb 2 (z:ℝ)⌉₊ := by
  have e (n : ℕ) : lg z ≤ n ↔ ⌈Real.logb 2 (z:ℝ)⌉₊ ≤ n := by
    rw [lg_iff,Nat.ceil_le,Real.logb_le_iff_le_rpow (by norm_num : (1:ℝ)<2) hz,
      Real.rpow_natCast]
    norm_cast
  exact le_antisymm ((e _).mpr le_rfl) ((e _).mp le_rfl)

theorem up_cast (q : ℚ) : ⌈q⌉₊ = ⌈(q:ℝ)⌉₊ := TM.roundQ_cast true q
theorem down_cast (q : ℚ) : ⌊q⌋₊ = ⌊(q:ℝ)⌋₊ := TM.roundQ_cast false q

def nearest (b : ℕ) (v : ℚ) : ℚ :=
  let x := 2^b*v
  let k := (⌊x⌋₊:ℚ)
  (if k+1/2 < x then k+1 else k)/2^b

theorem nearest_cast (b : ℕ) (v : ℚ) :
    (nearest b v : ℝ) = One.Paper.Grid.round b v := by
  unfold nearest One.Paper.Grid.round
  dsimp only
  rw [down_cast]
  have h (i : ℕ) : (i:ℝ)+1/2 < 2^b*(v:ℝ) ↔ (i:ℚ)+1/2 < 2^b*v := by
    have g : (((i:ℚ)+1/2:ℚ):ℝ) < ((2^b*v:ℚ):ℝ) ↔ (i:ℚ)+1/2 < 2^b*v := Rat.cast_lt
    push_cast at g;exact g
  simp only [Rat.cast_mul,Rat.cast_pow,Rat.cast_ofNat,h]
  split <;> push_cast <;> rfl

/-- Accumulate the current summand and partial sum. -/
def series (q z : ℚ) : ℕ → ℚ × ℚ
  | 0 => (1,1)
  | n+1 =>
    let p := series q z n
    let t := p.1*(n-q)*z/(n+1)
    (t,p.2+t)

theorem series_cast (q z : ℚ) (n : ℕ) :
    ((series q z n).1:ℝ) = Taylor.b q (-1) n * (z:ℝ)^n ∧
    ((series q z n).2:ℝ) = Taylor.P q (-1) n z := by
  induction n with
  | zero => simp [series,Taylor.b,Taylor.P]
  | succ n ih =>
    have a : ((series q z (n+1)).1:ℝ) = Taylor.b q (-1) (n+1) * (z:ℝ)^(n+1) := by
      rw [series,Taylor.b,pow_succ];dsimp only
      push_cast
      rw [ih.1];ring
    refine ⟨a,?_⟩
    change (((series q z n).2+(series q z (n+1)).1:ℚ):ℝ) = _
    rw [Rat.cast_add,ih.2,a,Taylor.P,Taylor.P,sum_range_succ (n:=n+1)]

def frac (q : ℚ) (m : ℕ) : ℕ → ℚ → ℚ
  | 0,z => z
  | n+1,z => if 1/2 ≤ z then (series q (1-z) (m+6)).2
    else (series q (1/2) (m+6)).2 * frac q m n (2*z)

theorem frac_cast (q : ℚ) (m n : ℕ) (z : ℚ) :
    (frac q m n z : ℝ) = RatGame.fraction q m n z := by
  induction n generalizing z with
  | zero => rfl
  | succ n ih =>
    have h : 1/2 ≤ (z:ℝ) ↔ (1:ℚ)/2 ≤ z := by
      have a : ((1/2:ℚ):ℝ) ≤ (z:ℝ) ↔ (1:ℚ)/2 ≤ z := Rat.cast_le
      push_cast at a;exact a
    rw [frac,RatGame.fraction]
    simp only [h]
    split <;> simp [(series_cast _ _ _).2,ih]

def pw (r : ℚ) (m : ℕ) (z : ℚ) :=
  let n := ⌊r⌋₊
  if r = n then z^n else z^n * frac (r-n) m m z

theorem pw_cast (r : ℚ) (m : ℕ) (z : ℚ) :
    (pw r m z:ℝ) = RatGame.pw r m z := by
  have h (n : ℕ) : (r:ℝ) = n ↔ r = (n:ℚ) := by norm_cast
  unfold pw RatGame.pw
  dsimp only
  simp only [down_cast,h]
  split <;> simp [frac_cast]

end FixedPoint.Online.Check
