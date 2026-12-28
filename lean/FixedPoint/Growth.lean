import FixedPoint.Scales

/-! Elementary envelopes for explicit polynomial bounds. Exponents are
natural numbers so the arithmetic of the bounds is checked by reduction. -/
noncomputable section
open Real
namespace FixedPoint.Cost

structure Base where
  x : ℝ
  large : 65536 ≤ x

namespace Base
variable (b : Base)
theorem two : 2 ≤ b.x := by linarith [b.large]
theorem one : 1 ≤ b.x := by linarith [b.two]
theorem pos : 0 < b.x := by linarith [b.two]
structure Fits (n : ℕ) (a : ℝ) : Prop where
  zero : 0 ≤ a
  upper : a ≤ b.x ^ n

theorem small {a : ℝ} (ha : 0 ≤ a) (h : a ≤ 65536) : b.Fits 1 a :=
  ⟨ha,by rw [pow_one];exact h.trans b.large⟩
theorem unit : b.Fits 0 1 := ⟨zero_le_one,by simp⟩
theorem start {a : ℝ} (ha : 0 ≤ a) (h : a ≤ b.x) : b.Fits 1 a := ⟨ha,by simpa using h⟩

variable {b} {i j : ℕ} {a c : ℝ}

theorem Fits.relax (h : b.Fits i a) (e : i ≤ j) : b.Fits j a :=
  ⟨h.zero,h.upper.trans (pow_le_pow_right₀ b.one e)⟩

theorem Fits.weaken (h : b.Fits i a) (g : 0 ≤ c) (f : c ≤ a) : b.Fits i c :=
  ⟨g,f.trans h.upper⟩

theorem Fits.up (h : b.Fits i a) {q : Base} (e : b.x ≤ q.x) : q.Fits i a :=
  ⟨h.zero,h.upper.trans (pow_le_pow_left₀ b.pos.le e _)⟩

theorem Fits.plus (h : b.Fits i a) (g : b.Fits j c) :
    b.Fits (max i j+1) (a+c) := by
  have h₁ := (h.relax (le_max_left i j)).upper
  have h₂ := (g.relax (le_max_right i j)).upper
  refine ⟨add_nonneg h.zero g.zero,?_⟩
  rw [pow_succ]
  linarith [mul_le_mul_of_nonneg_left b.two (pow_nonneg b.pos.le (max i j))]

theorem Fits.times (h : b.Fits i a) (g : b.Fits j c) : b.Fits (i+j) (a*c) :=
  ⟨mul_nonneg h.zero g.zero,by rw [pow_add]; exact mul_le_mul h.upper g.upper g.zero (pow_nonneg b.pos.le _)⟩

theorem Fits.pow (h : b.Fits i a) (k : ℕ) : b.Fits (i*k) (a^k) :=
  ⟨pow_nonneg h.zero _,by rw [pow_mul];exact pow_le_pow_left₀ h.zero h.upper _⟩

theorem Fits.ln (h : b.Fits i a) (ha : 1 ≤ a) : b.Fits i (log a) :=
  h.weaken (Real.log_nonneg ha) (Real.log_le_self h.zero)

theorem Fits.ceil (h : b.Fits i a) : b.Fits (i+1) (⌈a⌉₊:ℝ) := by
  have f := h.plus b.unit
  rw [max_eq_left (Nat.zero_le i)] at f
  exact f.weaken (Nat.cast_nonneg _) (Nat.ceil_lt_add_one h.zero).le

theorem Fits.floor (h : b.Fits i a) : b.Fits i (⌊a⌋₊:ℝ) :=
  h.weaken (Nat.cast_nonneg _) (Nat.floor_le h.zero)

theorem Fits.succ (h : b.Fits i (j:ℝ)) : b.Fits (i+1) ((j+1:ℕ):ℝ) := by
  have f := h.plus b.unit
  rw [max_eq_left (Nat.zero_le i)] at f
  simpa only [Nat.cast_add,Nat.cast_one] using f

theorem log_two : 1/2 ≤ log 2 := by
  have h := Real.log_le_sub_one_of_pos (by norm_num : 0 < (2:ℝ)⁻¹)
  rw [Real.log_inv] at h;linarith

theorem Fits.log₂ (h : b.Fits i (log a)) : b.Fits (i+1) (logb 2 a) := by
  have e := h.times (b.small (a := 2) (by norm_num) (by norm_num))
  have g : 0 < log 2 := by linarith [log_two]
  unfold Real.logb
  exact e.weaken (div_nonneg h.zero g.le) ((div_le_iff₀ g).mpr
    (by linarith [mul_le_mul_of_nonneg_left log_two h.zero]))

theorem Fits.degree (h : b.Fits i (log (1/a))) :
    b.Fits (i+2) (Params.degree a:ℝ) := h.log₂.ceil

theorem Fits.logInv (h : b.Fits i (log (1/a))) (g : b.Fits j (log c))
    (ha : 0 < a) (hc : 0 < c) :
    b.Fits (max i j+1) (log (1/(a/c))) := by
  rw [div_div_eq_mul_div,one_mul,← one_mul c,mul_comm, mul_div_assoc,
      mul_comm,Real.log_mul (by positivity) hc.ne']
  exact h.plus g

theorem Fits.logProd (h : b.Fits i (log (1/a))) (g : b.Fits j (log (1/c)))
    (ha : 0 < a) (hc : 0 < c) :
    b.Fits (max i j+1) (log (1/(a*c))) := by
  rw [show 1/(a*c) = (1/a)*(1/c) by ring,Real.log_mul (by positivity) (by positivity)]
  exact h.plus g

theorem Fits.logPow (h : b.Fits i (log (1/a))) (g : b.Fits j c) (ha : 0 < a) :
    b.Fits (j+i) (log (1/(a^c))) := by
  rw [one_div,←Real.inv_rpow ha.le,Real.log_rpow (by positivity),←one_div a]
  exact g.times h

def stretch (b : Base) (r : ℝ) : Base :=
  ⟨b.x ^ (max 1 r),b.large.trans (by
    simpa using Real.rpow_le_rpow_of_exponent_le b.one (le_max_left 1 r))⟩
theorem larger (b : Base) (r : ℝ) : b.x ≤ (b.stretch r).x := by
  simpa [stretch] using Real.rpow_le_rpow_of_exponent_le b.one (le_max_left 1 r)

theorem Fits.raise (h : b.Fits i a) (hc : 0 ≤ c) : (b.stretch c).Fits i (a^c) := by
  refine ⟨Real.rpow_nonneg h.zero _,(Real.rpow_le_rpow h.zero h.upper hc).trans ?_⟩
  change _ ≤ (b.x ^ max 1 c) ^ i
  rw [← Real.rpow_mul_natCast b.pos.le, mul_comm (max 1 c),
    Real.rpow_natCast_mul b.pos.le]
  exact Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ b.one) (le_max_right _ _)

end Base
end FixedPoint.Cost
