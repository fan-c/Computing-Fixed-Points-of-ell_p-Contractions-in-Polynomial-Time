import FixedPoint.Transfer

/-! In each failed round a whole grid cell of the comparator is rewarded,
and the rewarded cells have total normalized mass at most 1/4. -/
noncomputable section
open Finset Real
namespace FixedPoint.One
variable {J : Type} [Fintype J] [Nonempty J] [DecidableEq J] {m : ℕ} [NeZero m]
  {f : Map J} {p : J → Law (Fin m)} {τ : ℝ}

structure Round (f : Map J) (p : J → Law (Fin m)) (τ : ℝ) where
  c : Cloud J
  source : Generated (transformed f p) (f.g*τ/32) c
  spec : Concentrated (transformed f p) (f.g*τ/32) c
  l : J → c.A
  r : J → c.A
  low : ∀ j i, c.z (l j) j ≤ c.z i j
  high : ∀ j i, c.z i j ≤ c.z (r j) j
  est : c.A → ℝ
  error : ∀ i, |est i - dist₁ (f.G (physical p (c.z i))) (physical p (c.z i))| ≤ τ/8

theorem round_exists (f : Map J) (p : J → Law (Fin m)) (ht : 0 < τ) (ht' : τ ≤ 1) :
    Nonempty (Round f p τ) := by
  have hp := f.pos
  obtain ⟨c,gen,spec⟩ := balance (transformed f p) (δ := f.g*τ/32) (by positivity)
    (by nlinarith [mul_le_of_le_one_right hp.le ht', f.half])
  obtain ⟨a,_⟩ := c.μ.exists_le (fun _ => 0)
  have ha : (univ : Finset c.A).Nonempty := ⟨a,mem_univ _⟩
  choose l _ hl using fun j => exists_min_image univ (fun i => c.z i j) ha
  choose r _ hr using fun j => exists_max_image univ (fun i => c.z i j) ha
  exact ⟨⟨c,gen,spec,l,r,fun j i => hl j i (mem_univ _),fun j i => hr j i (mem_univ _),
    fun i => dist₁ (f.G (physical p (c.z i))) (physical p (c.z i)),fun i => by
      rw [sub_self,abs_zero];positivity⟩⟩

namespace Round
variable (b : Round f p τ)

def x (a : b.c.A) := physical p (b.c.z a)
def hit (j : J) (i : Fin m) := covers (b.x (b.l j) j) (b.x (b.r j) j) i
def q (j : J) := (p j).avg (fun i => flag (b.hit j i))
def fail := ∀ i, 3*τ/4 < b.est i

omit [Nonempty J] in
theorem cost : ∑ j, b.q j ≤ 1/4 := by
  have hl (j : J) : b.q j ≤ 2*(b.c.z (b.r j) j - b.c.z (b.l j) j) :=
    rank_charge (p j) (b.spec.cube _ j) (b.spec.cube _ j) (b.low j (b.r j))
  have h := sum_le_sum (s := univ) fun j _ => hl j
  rw [← mul_sum] at h
  linarith [b.spec.span b.r b.l]

omit [Nonempty J] in
theorem reject (h : b.fail) (i : b.c.A) : τ/2 < dist₁ (f.G (b.x i)) (b.x i) := by
  have he := (abs_le.mp (b.error i)).2
  unfold x
  linarith [h i,abs_nonneg (b.est i-dist₁ (f.G (physical p (b.c.z i))) (physical p (b.c.z i))),
    b.error i]

theorem good (ht : 0 < τ) {i : b.c.A} (h : b.est i ≤ 3*τ/4) :
    ∃ y, Dyadic y ∧ InCube y ∧ dist₁ y (b.x i) ≤ τ/16 ∧ dist₁ (f.G y) y ≤ τ := by
  have hx := phys_cube p (b.spec.cube i)
  obtain ⟨y,hd,hy,hm⟩ := rounded hx (by positivity : 0 < τ/16)
  refine ⟨y,hd,hy,hm,?_⟩
  let x := physical p (b.c.z i)
  have h₁ := triangle (f.G y) (f.G x) y
  have h₂ := triangle (f.G x) x y
  rw [symm x y] at h₂
  have h₃ : 0 ≤ dist₁ y x := sum_nonneg fun _ _ => abs_nonneg _
  have he : dist₁ (f.G x) x ≤ 7*τ/8 := by dsimp [x];linarith [(abs_le.mp (b.error i)).1]
  change dist₁ y x ≤ _ at hm
  have hc := f.lip y x hy hx
  linarith [mul_nonneg f.pos.le h₃]

omit [Nonempty J] in
theorem avoid {j : J} {k : Fin m} (miss : ¬b.hit j k) :
    ∃ y s : ℝ, cellLo k ≤ y ∧ y ≤ cellHi k ∧ |s| ≤ 1 ∧
      ∀ i, (y-b.x i j)*s = |y-b.x i j| ∧
        (b.c.z i j = 0 → 0 ≤ s) ∧ (b.c.z i j = 1 → s ≤ 0) := by
  have hm : 0 < (m:ℝ) := by exact_mod_cast NeZero.pos m
  have he : cellLo k ≤ cellHi k := div_le_div_of_nonneg_right (by linarith) hm.le
  have h₀ : 0 ≤ cellLo k := by unfold cellLo;positivity
  have h₁ : cellHi k ≤ 1 := (div_le_one hm).mpr (by exact_mod_cast k.isLt)
  unfold hit covers at miss
  by_cases ha : cellLo k < b.x (b.l j) j
  · refine ⟨cellLo k,-1,le_rfl,he,by norm_num,fun i => ?_⟩
    have hx : cellLo k < X (p j) (b.c.z i j) := ha.trans_le
      (X_le (p j) (b.spec.cube _ j) (b.spec.cube _ j) (b.low j i))
    exact ⟨by unfold x physical;rw [abs_of_neg (sub_neg.mpr hx)];ring,
      fun h => ((h₀.trans_lt hx).ne ((X_corners (p j) (b.spec.cube i j)).1 h).symm).elim,
      fun _ => by norm_num⟩
  have hb : b.x (b.r j) j < cellHi k := lt_of_not_ge fun e => miss ⟨le_of_not_gt ha,e⟩
  refine ⟨cellHi k,1,he,le_rfl,by norm_num,fun i => ?_⟩
  have hx : X (p j) (b.c.z i j) < cellHi k :=
    (X_le (p j) (b.spec.cube _ j) (b.spec.cube _ j) (b.high j i)).trans_lt hb
  exact ⟨by unfold x physical;rw [abs_of_pos (sub_pos.mpr hx),mul_one],fun _ => zero_le_one,
    fun h => ((hx.trans_le h₁).ne ((X_corners (p j) (b.spec.cube i j)).2 h)).elim⟩

omit [Nonempty J] in
theorem progress {v : J → ℝ} (hv : InCube v) (fix : f.G v = v)
    (ht : 0 < τ) (size : (Fintype.card J:ℝ)/m ≤ f.g*τ/32)
    (k : J → Fin m) (hk : ∀ j, cellLo (k j) ≤ v j ∧ v j ≤ cellHi (k j))
    (bad : b.fail) : ∃ j, b.hit j (k j) := by
  by_contra! miss
  choose y s hy₁ hy₂ hs h using fun j => b.avoid (miss j)
  have hm : 0 < (m:ℝ) := by exact_mod_cast NeZero.pos m
  have near : dist₁ y v ≤ f.g*τ/32 := by
    refine le_trans ?_ size
    have hh (j) : |y j-v j| ≤ 1/m := by
      have e : cellHi (k j) - cellLo (k j) = 1/m := by rw [cellHi,cellLo,← sub_div];ring
      exact abs_le.mpr ⟨by linarith [hy₁ j,(hk j).2],by linarith [hy₂ j,(hk j).1]⟩
    simpa [dist₁,← mul_div_assoc] using sum_le_sum (s := univ) (fun j _ => hh j)
  have he := b.spec.test s hs (fun i j => (h j i).2)
  obtain ⟨i,_,hi⟩ := b.c.μ.exists_le (fun i =>
    ∑ j, ((transformed f p).G (b.c.z i) j-b.c.z i j)*s j)
  have h₁ := hi.trans he
  have h₂ := signed_test f hv fix (phys_cube p (b.spec.cube i)) ht (b.reject bad i) near hs
    (fun j => (h j i).1)
  have eq : (∑ j, ((transformed f p).G (b.c.z i) j-b.c.z i j)*s j) =
      (∑ j,(f.G (physical p (b.c.z i)) j-physical p (b.c.z i) j)*s j)/2 := by
    rw [sum_div]
    exact sum_congr rfl fun j _ => by simp [transformed,transform];ring
  rw [eq] at h₁
  linarith [mul_pos f.pos ht]

end Round
end FixedPoint.One
