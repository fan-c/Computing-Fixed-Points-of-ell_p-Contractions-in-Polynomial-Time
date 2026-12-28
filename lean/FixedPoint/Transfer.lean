import FixedPoint.Ranks

/-! The contraction in rank coordinates and the signed test in physical
coordinates. The latter works at boundary points and grid vertices. -/
noncomputable section
open Finset
namespace FixedPoint.One
variable {J : Type} [Fintype J] [Nonempty J] (f : Map J)
  {m : ℕ} [NeZero m] (p : J → Law (Fin m))

theorem Map.fixed : ∃ s, InCube s ∧ f.G s = s := by
  let C := Set.Icc (0 : J → ℝ) 1
  have mem : ∀ x, x ∈ C ↔ InCube x := by simp [C,Set.mem_Icc,InCube,Pi.le_def,forall_and]
  let r := fun x => dist₁ (f.G x) x
  have hd : 0 < (Fintype.card J:ℝ) := by exact_mod_cast Fintype.card_pos
  have hc : ContinuousOn r C := by
    intro x hx
    rw [Metric.continuousWithinAt_iff]
    intro e he
    refine ⟨e/(2*Fintype.card J), by positivity, fun y hy hdist => ?_⟩
    have hxy : 2*dist₁ x y < e := by
      have hb : dist₁ x y ≤ Fintype.card J * dist y x := by
        rw [dist_comm,← dp_one]
        exact dp_bound le_rfl dist_nonneg (fun j => by
          simpa [Real.dist_eq] using dist_le_pi_dist x y j)
      rw [lt_div_iff₀ (by positivity)] at hdist
      linarith
    have hh := f.lip x y ((mem _).mp hx) ((mem _).mp hy)
    have h₁ := triangle (f.G y) (f.G x) y
    rw [symm (f.G y) (f.G x)] at h₁
    have h₂ := triangle (f.G y) y x
    rw [symm y x] at h₂
    rw [Real.dist_eq,abs_lt]
    have hpos : 0 ≤ dist₁ x y := sum_nonneg fun _ _ => abs_nonneg _
    dsimp [r]
    constructor <;> linarith [mul_nonneg f.pos.le hpos,
      triangle (f.G x) x y, triangle (f.G x) (f.G y) x]
  obtain ⟨s,hs,hm⟩ := isCompact_Icc.exists_isMinOn
    (show C.Nonempty from ⟨0,(mem _).mpr (fun _ => ⟨le_rfl,zero_le_one⟩)⟩) hc
  have hs' := (mem _).mp hs
  have h := f.cube s hs'
  have le : dist₁ (f.G s) s ≤ dist₁ (f.G (f.G s)) (f.G s) := hm ((mem _).mpr h)
  have eq : dist₁ (f.G s) s = 0 := by
    refine le_antisymm ?_ (sum_nonneg fun _ _ => abs_nonneg _)
    exact le_of_mul_le_mul_left (by linarith [f.lip _ _ h hs']) f.pos
  refine ⟨s,hs',?_⟩
  funext j
  exact sub_eq_zero.mp (abs_eq_zero.mp ((sum_eq_zero_iff_of_nonneg
    (fun i _ => abs_nonneg (f.G s i-s i))).mp eq j (mem_univ _)))

def physical (u : J → ℝ) (j : J) := X (p j) (u j)
def transform (u : J → ℝ) (j : J) :=
  u j + (f.G (physical p u) j-physical p u j)/2

omit [Nonempty J] [Fintype J] [NeZero m] in
theorem phys_cube {u : J → ℝ} (hu : InCube u) : InCube (physical p u) :=
  fun j => (X_spec _ (hu j)).1

omit [Nonempty J] in
theorem transformed_inside (u : J → ℝ) (hu : InCube u) : InCube (transform f p u) := by
  intro j
  obtain ⟨hs,he⟩ := X_spec (p j) (hu j)
  have hl := (rank_bounds (p j) hs.1).1
  have hr := (rank_bounds (p j) hs.2).1
  rw [he,rank_zero] at hl
  rw [he,rank_one] at hr
  obtain ⟨a,b⟩ := f.cube _ (phys_cube p hu) j
  unfold transform physical at *
  constructor <;> linarith

omit [Nonempty J] in
theorem transformed_lip (u v : J → ℝ) (hu : InCube u) (hv : InCube v) :
    dist₁ (transform f p u) (transform f p v) ≤
      (1-f.g/(2*m))*dist₁ u v := by
  have hs (j : J) := scale (p j) (hu j) (hv j)
  have ht : dist₁ u v ≤ m * dist₁ (physical p u) (physical p v) := by
    rw [dist₁,dist₁,mul_sum]
    exact sum_le_sum fun i _ => (hs i).1
  have le : dist₁ (transform f p u) (transform f p v) ≤
      (dist₁ u v-dist₁ (physical p u) (physical p v)/2) +
      dist₁ (f.G (physical p u)) (f.G (physical p v))/2 := by
    simp only [dist₁,sum_div,← sum_sub_distrib,← sum_add_distrib]
    apply sum_le_sum
    intro j _
    let x := physical p u
    let y := physical p v
    rw [show transform f p u j - transform f p v j =
      ((u j-x j/2)-(v j-y j/2))+(f.G x j-f.G y j)/2 by unfold transform;dsimp [x,y];ring]
    apply (abs_add_le _ _).trans
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
    exact add_le_add (hs j).2.le le_rfl
  have hm : 0 < (m:ℝ) := by exact_mod_cast NeZero.pos m
  have h' : f.g/(2*m)*dist₁ u v ≤ f.g*dist₁ (physical p u) (physical p v)/2 := by
    rw [div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith [mul_le_mul_of_nonneg_left ht f.pos.le]
  linarith [f.lip _ _ (phys_cube p hu) (phys_cube p hv)]

def transformed : Map J where
  G := transform f p
  g := f.g / (2*m)
  pos := div_pos f.pos (mul_pos (by norm_num) (by exact_mod_cast NeZero.pos m))
  half := by
    have hm : 1 ≤ (m:ℝ) := by exact_mod_cast NeZero.pos m
    rw [div_le_iff₀ (by linarith)];linarith [f.half]
  cube := transformed_inside f p
  lip := transformed_lip f p

omit [Nonempty J] in
theorem signed_test {v x y s : J → ℝ} {τ : ℝ} (hv : InCube v) (fix : f.G v = v)
    (hx : InCube x) (ht : 0 < τ) (reject : τ/2 < dist₁ (f.G x) x)
    (near : dist₁ y v ≤ f.g*τ/32) (hs : ∀ j, |s j| ≤ 1)
    (sg : ∀ j, (y j-x j)*s j = |y j-x j|) :
    f.g*τ/8 < ∑ j,(f.G x j-x j)*s j := by
  have con := f.lip x v hx hv
  rw [fix] at con
  have h₁ := triangle (f.G x) v x
  rw [symm v x] at h₁
  have hpos : 0 ≤ dist₁ x v := sum_nonneg fun _ _ => abs_nonneg _
  have h₂ : τ/4 < dist₁ x v := by linarith [mul_nonneg f.pos.le hpos]
  have h₃ := triangle x y v
  rw [symm x y] at h₃
  have h₄ := dual_bound s hs y (f.G x)
  have eq : ∑ j, (f.G x j-x j)*s j = dist₁ y x - ∑ j,(y j-f.G x j)*s j := by
    rw [dist₁,← sum_sub_distrib]
    exact sum_congr rfl fun j _ => by linarith [sg j]
  have h₅ := triangle y v (f.G x)
  rw [symm v (f.G x)] at h₅
  linarith [mul_lt_mul_of_pos_left h₂ f.pos, mul_pos f.pos ht]

end FixedPoint.One
