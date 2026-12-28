import FixedPoint.Profiles

/-! Current draft quantiles. Use the same sorted piecewise constant
profile as the forward solver, allowing arbitrary requested mass. -/
noncomputable section
open Finset
namespace FixedPoint

theorem State.monotone {J : Type} (b : State J) (j : J) : Monotone (b.cdf j) := by
  intro x y h
  apply sum_le_sum
  intro i _
  apply mul_le_mul_of_nonneg_left _ ((b.w j).pos i)
  exact div_le_div_of_nonneg_right
    (sub_le_sub (max_le_max le_rfl (min_le_min h le_rfl)) le_rfl)
    (sub_nonneg.mpr (b.range j i).2.1)

namespace Profile
variable {J : Type} {b : State J} {j : J} {p : Profile}

def Models.pick (h : p.Models b j) (tgt : ℝ) (h0 : 0 ≤ tgt) (h1 : tgt < 1) :
    {x : ℝ // x ∈ Set.Icc (0:ℝ) 1 ∧ b.cdf j x = tgt} := by
  let P := fun k : Fin p.n =>
    p.read (p.edge k.val) ≤ tgt ∧ tgt < p.read (p.edge (k.val+1))
  have ex : ∃ k, P k := by
    obtain ⟨a,c⟩ := ends_cdf b j
    obtain ⟨k,hk,l,r⟩ := first_crossing (n := p.n)
      (fun i => p.read (p.edge i) ≤ tgt)
      (by dsimp only;rw [p.first_edge,h.correct,a];exact h0)
      (by dsimp only;rw [p.last_edge,h.correct,c];exact not_le.mpr h1)
    exact ⟨⟨k,hk⟩,l,lt_of_not_ge r⟩
  let z := Scan.first P ex
  let k := z.val.val
  let u := p.edge k
  let v := p.edge (k+1)
  have hl : p.read u ≤ tgt := z.property.1
  have hr : tgt < p.read v := z.property.2
  have d : 0 < p.read v - p.read u := by linarith
  let t := (tgt-p.read u)/(p.read v-p.read u)
  have tl : 0 ≤ t := div_nonneg (by linarith) d.le
  have tr : t ≤ 1 := (div_le_one d).mpr (by linarith)
  have e : 0 ≤ u ∧ u < v ∧ v ≤ 1 := p.interval z.val.isLt
  let x := u+(v-u)*t
  have xl : u ≤ x := le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr e.2.1.le) tl)
  have xr : x ≤ v := by unfold x;nlinarith [e.2.1]
  refine ⟨x,⟨e.1.trans xl,xr.trans e.2.2⟩,?_⟩
  obtain ⟨c,form⟩ := h.segment z.val.isLt
  have fx : p.read x - p.read u = c*(x-u) := form x xl xr
  have fv : p.read v - p.read u = c*(v-u) := form v e.2.1.le le_rfl
  have tx : x-u = (v-u)*t := by unfold x;ring
  rw [← h.correct]
  rw [tx,← mul_assoc,← fv,show (p.read v-p.read u)*t = tgt-p.read u from
    mul_div_cancel₀ _ d.ne'] at fx
  linarith

def Models.quantile (h : p.Models b j) (q : ℝ) (h0 : 0 ≤ q) (h1 : q ≤ 1) :
    {x : ℝ // x ∈ Set.Icc (0:ℝ) 1 ∧ b.cdf j x = q} := by
  by_cases a : q = 0
  · exact ⟨0,⟨le_rfl,zero_le_one⟩,(ends_cdf b j).1.trans a.symm⟩
  by_cases z : q = 1
  · exact ⟨1,⟨zero_le_one,le_rfl⟩,(ends_cdf b j).2.trans z.symm⟩
  exact h.pick q h0 (lt_of_le_of_ne h1 z)

def Models.edgeAt (h : p.Models b j) {n : ℕ} (hn : 0 < n) (i : ℕ) (hi : i ≤ n) :=
  h.quantile (i/(n:ℝ)) (by positivity) ((div_le_one (by positivity : (0:ℝ)<n)).mpr
    (by exact_mod_cast hi))

theorem Models.equal_mass (h : p.Models b j) {n : ℕ} (hn : 0 < n) {i : ℕ} (hi : i < n) :
    let a := (h.edgeAt hn i hi.le).val
    let z := (h.edgeAt hn (i+1) hi).val
    a < z ∧ b.cdf j z - b.cdf j a = 1/(n:ℝ) := by
  intro a z
  have e : b.cdf j z - b.cdf j a = 1/(n:ℝ) := by
    rw [show b.cdf j z = _ from (h.edgeAt hn (i+1) hi).property.2,
        show b.cdf j a = _ from (h.edgeAt hn i hi.le).property.2,Nat.cast_succ]
    ring
  refine ⟨lt_of_not_ge ?_,e⟩
  intro no
  have := b.monotone j no
  linarith [show (0:ℝ) < 1/(n:ℝ) by positivity]

/-- If no iρ-quantile lies strictly between two points, the mass
of the interval is at most ρ. The final piece may be shorter. -/
theorem Models.mass_le (h : p.Models b j) {x y ρ : ℝ}
    (hρ : 0 < ρ) (hx : 0 ≤ x) (hy : y ≤ 1)
    (no : ∀ i : ℕ, ∀ u : (i:ℝ)*ρ ≤ 1,
      ¬(x < (h.quantile (i*ρ) (by positivity) u).val ∧
        (h.quantile (i*ρ) (by positivity) u).val < y)) :
    b.cdf j y - b.cdf j x ≤ ρ := by
  by_contra! large
  have hp : 0 ≤ b.cdf j x := (ends_cdf b j).1.ge.trans (b.monotone j hx)
  have hq : b.cdf j y ≤ 1 := (b.monotone j hy).trans (ends_cdf b j).2.le
  let i := ⌊b.cdf j x / ρ⌋₊ + 1
  have e : (i:ℝ) = (⌊b.cdf j x / ρ⌋₊:ℝ)+1 := Nat.cast_succ _
  have l : b.cdf j x < i*ρ :=
    (div_lt_iff₀ hρ).mp ((Nat.lt_floor_add_one _).trans_eq e.symm)
  have r : (i:ℝ)*ρ < b.cdf j y := by
    rw [e,add_mul,one_mul]
    linarith [(le_div_iff₀ hρ).mp (Nat.floor_le (div_nonneg hp hρ.le))]
  let v := h.quantile (i*ρ) (by positivity) (r.le.trans hq)
  have a := v.property.2
  apply no i (r.le.trans hq)
  exact ⟨lt_of_not_ge (fun hn => l.not_ge (a.ge.trans (b.monotone j hn))),
    lt_of_not_ge (fun hn => r.not_ge ((b.monotone j hn).trans a.le))⟩

end Profile
end FixedPoint
