import FixedPoint.OneWeights

/-! The dyadic grid is a denotation. Store one band per update.
For a band [a,b], l and r are its two OLD CDF values. The weighted
inverse of A*x + B*CDF(x) takes one recursive branch per band. -/
noncomputable section
open Finset
namespace FixedPoint.One.Bands

structure Band where
  a : ℝ
  b : ℝ
  l : ℝ
  r : ℝ

def addMass (e : Band) (x y : ℝ) :=
  if x ≤ e.a then 0 else if e.b ≤ x then e.r-e.l else y-e.l

def eval : List Band → ℝ → ℝ
  | [], x => x
  | e :: es, x =>
    let y := eval es x
    (y + boost * addMass e x y)/(1+boost*(e.r-e.l))

def inverse : List Band → ℝ → ℝ → ℝ → ℝ
  | [], A, B, u => u/(A+B)
  | e :: es, A, B, u =>
    let C := B/(1+boost*(e.r-e.l))
    if u ≤ A*e.a + C*e.l then inverse es A C u
    else if A*e.b + C*(e.r+boost*(e.r-e.l)) ≤ u then inverse es A C (u-C*(boost*(e.r-e.l)))
    else inverse es A ((1+boost)*C) (u+C*(boost*e.l))

variable {m : ℕ} [NeZero m] (p : Law (Fin m))

def cdf (x : ℝ) := p.avg (fun i => frac i x)

omit [NeZero m] in
theorem mono : Monotone (cdf p) :=
  fun _ _ h => p.mono (fun i => sub_nonneg.mp (rise i h).1)

theorem uniform_cdf {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) : cdf (uniform m) x = x := by
  let g := fun i : ℕ => min (m*x) (i:ℝ)
  have step (i : Fin m) : frac i x = g (i.val+1)-g i.val := by
    dsimp [frac,unit,g]
    push_cast
    simp only [max_def,min_def]
    split_ifs <;> linarith
  have hm : 0 < (m:ℝ) := by exact_mod_cast NeZero.pos m
  have h₀ : g 0 = 0 := by simp [g,mul_nonneg hm.le hx.1]
  have h₁ : g m = m*x := min_eq_left (mul_le_of_le_one_right hm.le hx.2)
  simp only [cdf,uniform,Law.avg,step,← mul_sum]
  rw [Fin.sum_univ_eq_sum_range (fun i => g (i+1)-g i),sum_range_sub,h₁,h₀]
  field_simp
  ring

/-- The invariant records both directions. It only asks for correctness
of the generalized inverse on the image of [0,1]. -/
structure Models (es : List Band) : Prop where
  forward : ∀ x ∈ Set.Icc (0:ℝ) 1, eval es x = cdf p x
  back : ∀ x ∈ Set.Icc (0:ℝ) 1, ∀ A B : ℝ, 0 < A → 0 ≤ B →
    inverse es A B (A*x + B*cdf p x) = x

theorem initial (m : ℕ) [NeZero m] : Models (uniform m) [] := by
  refine ⟨fun _ hx => (uniform_cdf hx).symm,?_⟩
  intro x hx A B ha hb
  rw [inverse,uniform_cdf hx,← add_mul,mul_div_cancel_left₀ _ (by positivity : 0 < A+B).ne']

variable {p} {es : List Band}

omit [NeZero m] in
theorem Models.read (h : Models p es) {u : ℝ} (hu : u ∈ Set.Icc (0:ℝ) 1) :
    inverse es (1/2) (1/2) u = X p u := by
  obtain ⟨hx,he⟩ := X_spec p hu
  have e : 1/2*X p u + 1/2*cdf p (X p u) = u := by
    unfold rank at he
    unfold cdf
    linarith
  exact (congrArg (inverse es (1/2) (1/2)) e.symm).trans
    (h.back _ hx _ _ (by norm_num) (by norm_num))

omit [NeZero m] in
/-- Generic extension by one full-mass band, independent of how the two
grid-aligned endpoints were found. -/
theorem Models.extend {q : Law (Fin m)} (h : Models p es)
    {a b : ℝ} (ha : a ∈ Set.Icc (0:ℝ) 1) (hb : b ∈ Set.Icc (0:ℝ) 1) (hab : a ≤ b)
    (upd : ∀ x ∈ Set.Icc (0:ℝ) 1,
      cdf q x = (cdf p x + boost * addMass ⟨a,b,cdf p a,cdf p b⟩ x (cdf p x)) /
        (1+boost*(cdf p b-cdf p a))) :
    Models q (⟨a,b,eval es a,eval es b⟩ :: es) := by
  rw [h.forward a ha,h.forward b hb]
  refine ⟨fun x hx => ?_,?_⟩
  · rw [eval,h.forward x hx,upd x hx]
  intro x hx A B hA hB
  let C := B/(1+boost*(cdf p b-cdf p a))
  have rise' := mono p hab
  have h₀ := boost_pos
  have h₁ := mul_nonneg h₀.le (sub_nonneg.mpr rise')
  have pos : 0 ≤ C := div_nonneg hB (by linarith)
  have eq : A*x + B*cdf q x =
      A*x + C*(cdf p x + boost * addMass ⟨a,b,cdf p a,cdf p b⟩ x (cdf p x)) := by
    rw [upd x hx]
    unfold C
    ring
  rw [eq,inverse]
  dsimp only [addMass]
  by_cases xl : x ≤ a
  · rw [if_pos xl,mul_zero,add_zero]
    have le := add_le_add (mul_le_mul_of_nonneg_left xl hA.le)
      (mul_le_mul_of_nonneg_left (mono p xl) pos)
    rw [if_pos le]
    exact h.back x hx A C hA pos
  have ax := lt_of_not_ge xl
  have lt := mul_lt_mul_of_pos_left ax hA
  have le := mono p ax.le
  have h₂ := mul_nonneg h₀.le (sub_nonneg.mpr le)
  rw [if_neg xl]
  by_cases xr : b ≤ x
  · rw [if_pos xr]
    have gt : A*a+C*cdf p a < A*x+C*(cdf p x+boost*(cdf p b-cdf p a)) :=
      add_lt_add_of_lt_of_le lt (mul_le_mul_of_nonneg_left (by linarith) pos)
    have hr := add_le_add (mul_le_mul_of_nonneg_left xr hA.le)
      (mul_le_mul_of_nonneg_left (add_le_add (mono p xr) (le_refl (boost*(cdf p b-cdf p a)))) pos)
    rw [if_neg gt.not_ge,if_pos hr]
    convert h.back x hx A C hA pos using 1
    congr 1
    unfold C
    ring
  · rw [if_neg xr]
    have gt : A*a+C*cdf p a < A*x+C*(cdf p x+boost*(cdf p x-cdf p a)) :=
      add_lt_add_of_lt_of_le lt (mul_le_mul_of_nonneg_left (by linarith) pos)
    have xb := lt_of_not_ge xr
    have hr : A*x+C*(cdf p x+boost*(cdf p x-cdf p a)) < A*b+C*(cdf p b+boost*(cdf p b-cdf p a)) :=
      add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left xb hA)
        (mul_le_mul_of_nonneg_left (add_le_add (mono p xb.le) (mul_le_mul_of_nonneg_left
          (sub_le_sub (mono p xb.le) le_rfl) h₀.le)) pos)
    rw [if_neg gt.not_ge,if_neg hr.not_ge]
    convert h.back x hx A ((1+boost)*C) hA (by positivity) using 1
    congr 1
    unfold C
    ring

end FixedPoint.One.Bands
