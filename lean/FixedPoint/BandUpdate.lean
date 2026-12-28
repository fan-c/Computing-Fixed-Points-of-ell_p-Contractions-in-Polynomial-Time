import FixedPoint.RankBands

/-! Implementation of a failed signed round by pushing a single band.
A reversed pair of rounded endpoints becomes an empty band. -/
noncomputable section
open Finset
namespace FixedPoint.One.Bands
variable {m : ℕ} [NeZero m]

theorem before (i : Fin m) {x : ℝ} (h : x ≤ cellLo i) : frac i x = 0 := by
  have hm : 0 < (m:ℝ) := by exact_mod_cast NeZero.pos m
  have e := (le_div_iff₀ hm).mp h
  exact max_eq_left ((min_le_right _ _).trans (by linarith))

theorem after (i : Fin m) {x : ℝ} (h : cellHi i ≤ x) : frac i x = 1 := by
  have hm : 0 < (m:ℝ) := by exact_mod_cast NeZero.pos m
  have e := (div_le_iff₀ hm).mp h
  rw [frac,unit,min_eq_left (by linarith),max_eq_right zero_le_one]

def left (m : ℕ) (x : ℝ) : ℝ := (⌈(m:ℝ)*x⌉₊:ℝ)/m
def right (m : ℕ) (x y : ℝ) : ℝ := ((max ⌈(m:ℝ)*x⌉₊ ⌊(m:ℝ)*y⌋₊:ℕ):ℝ)/m

theorem ends {x y : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) (hy : y ∈ Set.Icc (0:ℝ) 1) :
    left m x ∈ Set.Icc (0:ℝ) 1 ∧ right m x y ∈ Set.Icc (0:ℝ) 1 ∧
    left m x ≤ right m x y := by
  have hm : 0 < (m:ℝ) := by exact_mod_cast NeZero.pos m
  have h : ⌈(m:ℝ)*x⌉₊ ≤ m := Nat.ceil_le.mpr (mul_le_of_le_one_right hm.le hx.2)
  have g : ⌊(m:ℝ)*y⌋₊ ≤ m := by
    exact_mod_cast (Nat.floor_le (mul_nonneg hm.le hy.1)).trans
      (mul_le_of_le_one_right hm.le hy.2)
  unfold left right
  exact ⟨⟨by positivity,(div_le_one hm).mpr (Nat.cast_le.mpr h)⟩,
    ⟨by positivity,(div_le_one hm).mpr (Nat.cast_le.mpr (max_le h g))⟩,
    div_le_div_of_nonneg_right (Nat.cast_le.mpr (le_max_left _ _)) hm.le⟩

theorem classify {x y : ℝ} (i : Fin m) :
    (covers x y i ∧ left m x ≤ cellLo i ∧ cellHi i ≤ right m x y) ∨
    (¬covers x y i ∧ (cellHi i ≤ left m x ∨ right m x y ≤ cellLo i)) := by
  have hm : 0 < (m:ℝ) := by exact_mod_cast NeZero.pos m
  have h : x ≤ cellLo i ↔ ⌈(m:ℝ)*x⌉₊ ≤ i.val := by
    rw [cellLo,le_div_iff₀ hm,mul_comm,Nat.ceil_le]
  have g : cellHi i ≤ y ↔ i.val+1 ≤ ⌊(m:ℝ)*y⌋₊ := by
    rw [cellHi,div_le_iff₀ hm,mul_comm,← Nat.cast_succ]
    constructor
    · exact Nat.le_floor
    · intro e
      have hp : 0 < ⌊(m:ℝ)*y⌋₊ := by omega
      exact (Nat.cast_le.mpr e).trans
        (Nat.floor_le (Nat.floor_pos.mp hp |>.trans' (by norm_num)))
  simp only [covers,h,g]
  simp only [cellLo,cellHi,left,right,← Nat.cast_succ,div_le_div_iff_of_pos_right hm,
    Nat.cast_le]
  omega

variable {p : Law (Fin m)}

theorem part {x y : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) (hy : y ∈ Set.Icc (0:ℝ) 1)
    (v : ℝ) :
    p.avg (fun i => flag (covers x y i)*frac i v) =
      addMass ⟨left m x,right m x y,cdf p (left m x),cdf p (right m x y)⟩ v (cdf p v) := by
  let a := left m x
  let b := right m x y
  have hab : a ≤ b := (ends (m := m) hx hy).2.2
  have zero (i : Fin m) {z : ℝ} (hz : a ≤ z) (hz' : z ≤ b) (miss : ¬covers x y i) :
      frac i z = frac i a := by
    rcases ((classify i).resolve_left (fun h => miss h.1)).2 with l|r
    · rw [after i (l.trans hz),after i l]
    · rw [before i (hz'.trans r),before i (hab.trans r)]
  change _ = addMass ⟨a,b,cdf p a,cdf p b⟩ v (cdf p v)
  dsimp only [addMass]
  by_cases h : v ≤ a
  · rw [if_pos h,← p.const 0]
    apply congrArg p.avg
    funext i
    rcases classify (x := x) (y := y) i with hit|miss
    · rw [before i (h.trans hit.2.1),mul_zero]
    · rw [flag_no miss.1,zero_mul]
  rw [if_neg h]
  by_cases hb : b ≤ v
  · rw [if_pos hb,cdf,cdf,← Law.sub]
    apply congrArg p.avg
    funext i
    rcases classify (x := x) (y := y) i with hit|miss
    · rw [flag_yes hit.1,after i (hit.2.2.trans hb),after i hit.2.2,
        before i hit.2.1,one_mul,sub_zero]
    · rw [flag_no miss.1,zero_mul,zero i hab le_rfl miss.1,sub_self]
  · rw [if_neg hb,cdf,cdf,← Law.sub]
    apply congrArg p.avg
    funext i
    rcases classify (x := x) (y := y) i with hit|miss
    · rw [flag_yes hit.1,before i hit.2.1,one_mul,sub_zero]
    · rw [flag_no miss.1,zero_mul,zero i (le_of_not_ge h) (le_of_not_ge hb) miss.1,sub_self]

theorem total {x y : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) (hy : y ∈ Set.Icc (0:ℝ) 1) :
    p.avg (fun i => flag (covers x y i)) = cdf p (right m x y) - cdf p (left m x) := by
  have hab := (ends (m := m) hx hy).2.2
  rw [cdf,cdf,← Law.sub]
  apply congrArg p.avg
  funext i
  rcases classify (x := x) (y := y) i with hit|miss
  · rw [flag_yes hit.1,after i hit.2.2,before i hit.2.1,sub_zero]
  · rw [flag_no miss.1]
    rcases miss.2 with h|h
    · rw [after i (h.trans hab),after i h,sub_self]
    · rw [before i h,before i (hab.trans h),sub_self]

def push (m : ℕ) (es : List Band) (x y : ℝ) :=
  let a := left m x
  let b := right m x y
  (⟨a,b,eval es a,eval es b⟩ : Band) :: es

variable {J : Type} [Fintype J] [DecidableEq J] {f : Map J} {τ : ℝ}
  {w : J → Law (Fin m)} {es : List Band}

theorem Models.update (b : Round f w τ) (j : J) (h : Models (w j) es) :
    Models (b.update j) (push m es (b.x (b.l j) j) (b.x (b.r j) j)) := by
  have hx := phys_cube w (b.spec.cube (b.l j)) j
  have hy := phys_cube w (b.spec.cube (b.r j)) j
  change b.x (b.l j) j ∈ Set.Icc (0:ℝ) 1 at hx
  change b.x (b.r j) j ∈ Set.Icc (0:ℝ) 1 at hy
  obtain ⟨ha,hb,hab⟩ := ends (m := m) hx hy
  apply h.extend ha hb hab
  intro v _
  have e : b.q j = cdf (w j) (right m (b.x (b.l j) j) (b.x (b.r j) j)) -
      cdf (w j) (left m (b.x (b.l j) j)) := total hx hy
  rw [← part (p := w j) hx hy v,← e]
  unfold cdf Law.avg
  simp_rw [b.weight,div_mul_eq_mul_div,← sum_div]
  rw [mul_sum,← sum_add_distrib]
  congr 1
  apply sum_congr rfl
  intro i _
  unfold Round.hit
  ring

end FixedPoint.One.Bands
