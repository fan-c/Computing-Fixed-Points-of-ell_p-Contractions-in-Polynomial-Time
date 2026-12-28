import FixedPoint.Balance

/-! Rank coordinates. Each cell contributes its traversed fraction to
the cumulative weight, and the uniform half contributes x/2. -/
noncomputable section
open Finset
namespace FixedPoint.One
variable {m : ℕ} [NeZero m] (p : Law (Fin m))

def frac (j : Fin m) (x : ℝ) := unit (m*x-j.val)
def rank (x : ℝ) := (x+p.avg (fun j => frac j x))/2
def cellLo (j : Fin m) : ℝ := j.val/(m:ℝ)
def cellHi (j : Fin m) : ℝ := ((j.val:ℝ)+1)/m
def covers (a b : ℝ) (j : Fin m) := a ≤ cellLo j ∧ cellHi j ≤ b

theorem in_cell (x : ℝ) (hx : x ∈ Set.Icc (0:ℝ) 1) :
    ∃ j : Fin m, cellLo j ≤ x ∧ x ≤ cellHi j := by
  have hm : 0 < (m:ℝ) := by exact_mod_cast NeZero.pos m
  by_cases h : x < 1
  · have lt : ⌊(m:ℝ)*x⌋₊ < m :=
      (Nat.floor_lt (by nlinarith [hx.1])).mpr (by nlinarith)
    refine ⟨⟨_,lt⟩,?_⟩
    simp only [cellLo,cellHi,div_le_iff₀ hm,le_div_iff₀ hm]
    constructor
    · rw [mul_comm];exact Nat.floor_le (by nlinarith [hx.1])
    · rw [mul_comm];exact (Nat.lt_floor_add_one _).le
  · have he : x = 1 := le_antisymm hx.2 (le_of_not_gt h)
    have hn : 0 < m := NeZero.pos _
    have h₁ : ((m-1:ℕ):ℝ)+1 = m := by exact_mod_cast Nat.sub_add_cancel hn
    refine ⟨⟨m-1,by omega⟩,?_⟩
    simp only [cellLo,cellHi,div_le_iff₀ hm,le_div_iff₀ hm,he]
    constructor <;> linarith

omit [NeZero m] in
theorem rise (j : Fin m) {x y : ℝ} (h : x ≤ y) :
    0 ≤ frac j y - frac j x ∧ frac j y - frac j x ≤ m*(y-x) := by
  have hm := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) m)
  have hl : frac j x ≤ frac j y :=
    max_le_max le_rfl (min_le_min le_rfl (sub_le_sub_right hm _))
  have ha := unit_lip (m*y-j.val) (m*x-j.val)
  rw [abs_of_nonneg (sub_nonneg.mpr (sub_le_sub_right hm (j.val:ℝ)))] at ha
  exact ⟨sub_nonneg.mpr hl, (le_abs_self _).trans (ha.trans_eq (by ring))⟩

theorem rank_bounds {x y : ℝ} (h : x ≤ y) :
    (y-x)/2 ≤ rank p y-rank p x ∧ rank p y-rank p x ≤ m*(y-x) := by
  have h₁ := p.ge (fun j => (rise j h).1)
  have h₂ := p.le (fun j => (rise j h).2)
  rw [Law.sub] at h₁ h₂
  have hm : 1 ≤ (m:ℝ) := by exact_mod_cast NeZero.pos m
  unfold rank;constructor <;> nlinarith [mul_le_mul_of_nonneg_right hm (sub_nonneg.mpr h)]

theorem rank_strict : StrictMono (rank p) := fun _ _ h => by linarith [(rank_bounds p h.le).1]

omit [NeZero m] in
theorem rank_zero : rank p 0 = 0 := by
  have hz (j : Fin m) : frac j 0 = 0 := by
    apply max_eq_left
    exact (min_le_right _ _).trans (by simp)
  simp [rank,hz]

omit [NeZero m] in
theorem rank_one : rank p 1 = 1 := by
  have ho (j : Fin m) : frac j 1 = 1 := by
    have h : (j.val:ℝ)+1 ≤ m := by exact_mod_cast j.isLt
    unfold frac unit
    rw [min_eq_left (by linarith),max_eq_right zero_le_one]
  simp [rank,ho]

omit [NeZero m] in
theorem inverse_exists {u : ℝ} (hu : u ∈ Set.Icc (0:ℝ) 1) :
    ∃ x ∈ Set.Icc (0:ℝ) 1, rank p x = u := by
  apply intermediate_value_Icc zero_le_one
    (show ContinuousOn (rank p) (Set.Icc (0:ℝ) 1) from by unfold rank Law.avg frac unit;fun_prop)
  simpa [rank_zero,rank_one] using hu

def X (u : ℝ) := if h : u ∈ Set.Icc (0:ℝ) 1 then (inverse_exists p h).choose else 0

omit [NeZero m] in
theorem X_spec {u : ℝ} (hu : u ∈ Set.Icc (0:ℝ) 1) :
    X p u ∈ Set.Icc (0:ℝ) 1 ∧ rank p (X p u) = u := by
  rw [X,dif_pos hu]
  exact (inverse_exists p hu).choose_spec

theorem X_corners {u : ℝ} (hu : u ∈ Set.Icc (0:ℝ) 1) :
    (u = 0 → X p u = 0) ∧ (u = 1 → X p u = 1) := by
  exact ⟨fun h => (rank_strict p).injective ((X_spec p hu).2.trans (h.trans (rank_zero p).symm)),
    fun h => (rank_strict p).injective ((X_spec p hu).2.trans (h.trans (rank_one p).symm))⟩

theorem X_le {u v : ℝ} (hu : u ∈ Set.Icc (0:ℝ) 1) (hv : v ∈ Set.Icc (0:ℝ) 1)
    (h : u ≤ v) : X p u ≤ X p v :=
  (rank_strict p).le_iff_le.mp (by rw [(X_spec p hu).2,(X_spec p hv).2];exact h)

theorem scale {u v : ℝ} (hu : u ∈ Set.Icc (0:ℝ) 1) (hv : v ∈ Set.Icc (0:ℝ) 1) :
    |u-v| ≤ m*|X p u-X p v| ∧
      |(u-X p u/2)-(v-X p v/2)| = |u-v| - |X p u-X p v|/2 := by
  rcases le_total u v with h|h
  · have hx := X_le p hu hv h
    have hh := rank_bounds p hx
    rw [(X_spec p hu).2,(X_spec p hv).2] at hh
    rw [abs_of_nonpos (sub_nonpos.mpr h),abs_of_nonpos (sub_nonpos.mpr hx),
      abs_of_nonpos (by linarith [hh.1])]
    constructor <;> linarith [hh.2]
  · have hx := X_le p hv hu h
    have hh := rank_bounds p hx
    rw [(X_spec p hu).2,(X_spec p hv).2] at hh
    rw [abs_of_nonneg (sub_nonneg.mpr h),abs_of_nonneg (sub_nonneg.mpr hx),
      abs_of_nonneg (by linarith [hh.1])]
    constructor <;> linarith [hh.2]

theorem rank_charge {u v : ℝ} (hu : u ∈ Set.Icc (0:ℝ) 1) (hv : v ∈ Set.Icc (0:ℝ) 1)
    (h : u ≤ v) :
    p.avg (fun j => flag (covers (X p u) (X p v) j)) ≤ 2*(v-u) := by
  have hx := X_le p hu hv h
  have hm : 0 < (m:ℝ) := by exact_mod_cast NeZero.pos m
  have e (j : Fin m) : flag (covers (X p u) (X p v) j) ≤ frac j (X p v)-frac j (X p u) := by
    by_cases hh : covers (X p u) (X p v) j
    · rw [flag_yes hh]
      have hl := (le_div_iff₀ hm).mp hh.1
      have hr := (div_le_iff₀ hm).mp hh.2
      have ha : frac j (X p u) = 0 := max_eq_left ((min_le_right _ _).trans (by linarith))
      have hb : frac j (X p v) = 1 := by
        rw [frac,unit,min_eq_left (by linarith),max_eq_right zero_le_one]
      rw [ha,hb,sub_zero]
    rw [flag_no hh];exact (rise j hx).1
  have le := p.mono e
  rw [Law.sub] at le
  have a := (X_spec p hu).2
  have b := (X_spec p hv).2
  unfold rank at a b
  linarith

end FixedPoint.One
