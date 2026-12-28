import FixedPoint.Layout

/-! A proportional cut of step weights. We split at the median of the
piecewise uniform law. Empty pieces have zero weight, and every positive
piece lies strictly on one side when represented by its midpoint. -/
noncomputable section
open Finset
namespace FixedPoint
namespace Mesh
variable {n : ℕ} (m : Mesh n) (x : ℝ)

def middle (i : ℕ) := max (m.cut i) (min x (m.cut (i+1)))
def halve (k : ℕ) := if k%2 = 0 then m.cut (k/2) else m.middle x (k/2)

theorem bounds (i : ℕ) : m.cut i ≤ m.middle x i ∧ m.middle x i ≤ m.cut (i+1) :=
  ⟨le_max_left _ _,max_le (m.mono (Nat.le_succ _)) (min_le_right _ _)⟩
theorem even (i : ℕ) : m.halve x (2*i) = m.cut i := by
  simp [halve]
theorem odd (i : ℕ) : m.halve x (2*i+1) = m.middle x i := by
  simp [halve,show (2*i+1)%2 = 1 by omega,show (2*i+1)/2 = i by omega]

def bisect : Mesh (n*2) where
  cut := m.halve x
  start := by simpa using m.even x 0 |>.trans m.start
  finish := by rw [mul_comm,m.even,m.finish]
  mono := by
    apply monotone_nat_of_le_succ
    intro k
    rcases show (∃ i, k = 2*i) ∨ (∃ i, k = 2*i+1) from by
      by_cases h : k%2 = 0
      · exact Or.inl ⟨k/2,by omega⟩
      · exact Or.inr ⟨k/2,by omega⟩ with ⟨i,rfl⟩|⟨i,rfl⟩
    · rw [m.even,m.odd]; exact (m.bounds x i).1
    · rw [m.odd,show 2*i+1+1=2*(i+1) by omega,m.even];exact (m.bounds x i).2
end Mesh

namespace State
variable {J : Type} (b : State J) (j : J) (i : Fin b.N)
theorem range : 0 ≤ b.lo j i ∧ b.lo j i ≤ b.hi j i ∧ b.hi j i ≤ 1 := by
  have a := (b.m j).mono (Nat.zero_le i.val)
  have c := (b.m j).mono (show i.val+1 ≤ b.N from i.isLt)
  rw [(b.m j).start] at a
  rw [(b.m j).finish] at c
  exact ⟨a,(b.m j).mono (Nat.le_succ _),c⟩

def leftMass (x : ℝ) := (b.w j).w i *
  (((b.m j).middle x i.val - b.lo j i)/(b.hi j i - b.lo j i))
def rightMass (x : ℝ) := (b.w j).w i - b.leftMass j i x

theorem divide (x : ℝ) :
    0 ≤ b.leftMass j i x ∧ 0 ≤ b.rightMass j i x ∧
    ((b.m j).middle x i.val = b.lo j i → b.leftMass j i x = 0) ∧
    ((b.m j).middle x i.val = b.hi j i → b.rightMass j i x = 0) := by
  have h : b.lo j i ≤ (b.m j).middle x i.val ∧
      (b.m j).middle x i.val ≤ b.hi j i := (b.m j).bounds x i
  have hw := (b.w j).pos i
  unfold rightMass leftMass
  rcases (b.range j i).2.1.eq_or_lt with e|e
  · simp [b.zero j i e]
  have hd := sub_pos.mpr e
  refine ⟨mul_nonneg hw (div_nonneg (sub_nonneg.mpr h.1) hd.le),sub_nonneg.mpr ?_,?_,?_⟩
  · exact mul_le_of_le_one_right hw ((div_le_one hd).mpr (sub_le_sub h.2 le_rfl))
  · intro he; simp [he]
  · intro he; simp [he,hd.ne']

theorem median_exists : ∃ x ∈ Set.Icc (0:ℝ) 1, ∑ k, b.leftMass j k x = 1/2 := by
  let f (x : ℝ) := ∑ k, b.leftMass j k x
  have hc : Continuous f := by
    unfold f leftMass Mesh.middle
    apply continuous_finset_sum
    intro k _
    exact continuous_const.mul (((continuous_const.max (continuous_id.min
      continuous_const)).sub continuous_const).div_const _)
  have a : f 0 = 0 := by
    apply sum_eq_zero
    intro k _
    apply (b.divide j k 0).2.2.1
    exact max_eq_left ((min_le_left _ _).trans (b.range j k).1)
  have c : f 1 = 1 := by
    refine Eq.trans ?_ (b.w j).total
    apply sum_congr rfl
    intro k _
    have he := (b.divide j k 1).2.2.2 (by
      change max (b.lo j k) (min 1 (b.hi j k)) = b.hi j k
      rw [min_eq_right (b.range j k).2.2,max_eq_right (b.range j k).2.1])
    exact (sub_eq_zero.mp he).symm
  exact intermediate_value_Icc zero_le_one hc.continuousOn
    (show (1/2:ℝ) ∈ Set.Icc (f 0) (f 1) by rw [a,c];constructor <;> norm_num)

def center (b : State J) : Atoms J (Fin b.N) where
  u j k := (b.lo j k + b.hi j k)/2
  cube j k := by
    obtain ⟨h1,h2,h3⟩ := b.range j k
    constructor <;> linarith

theorem centered : b.lo j i ≤ b.center.u j i ∧ b.center.u j i ≤ b.hi j i := by
  dsimp [center]
  constructor <;> linarith [(b.range j i).2.1]

abbrev pair {n : ℕ} (k : Fin n) (s : Fin 2) := finProdFinEquiv (k,s)
theorem sum_pairs {n : ℕ} (f : Fin (n*2) → ℝ) :
    ∑ k, f k = ∑ k : Fin n, (f (pair k 0) + f (pair k 1)) := by
  rw [← (finProdFinEquiv (m := n) (n := 2)).sum_comp f, Fintype.sum_prod_type]
  simp only [Fin.sum_univ_two,pair]

variable (x : J → ℝ)
def cutter (j : J) (k : Fin (b.N*2)) : ℝ :=
  let a := finProdFinEquiv.symm k
  if a.2 = 0 then b.leftMass j a.1 (x j) else b.rightMass j a.1 (x j)

theorem cutL : b.cutter x j (pair i 0) = b.leftMass j i (x j) := by simp [cutter,pair]
theorem cutR : b.cutter x j (pair i 1) = b.rightMass j i (x j) := by simp [cutter,pair]

theorem each_child {p : Fin (b.N*2) → Prop}
    (hl : ∀ i, p (pair i 0)) (hr : ∀ i, p (pair i 1)) : ∀ k, p k := by
  intro k
  obtain ⟨⟨i,s⟩,rfl⟩ := (finProdFinEquiv (m := b.N) (n := 2)).surjective k
  fin_cases s
  · exact hl i
  · exact hr i

theorem sides :
    let u := (b.m j).bisect (x j)
    u.cut (pair i 0).val = b.lo j i ∧
    u.cut ((pair i 0).val+1) = (b.m j).middle (x j) i.val ∧
    u.cut (pair i 1).val = (b.m j).middle (x j) i.val ∧
    u.cut ((pair i 1).val+1) = b.hi j i := by
  dsimp only [Mesh.bisect]
  rw [show (pair i 0).val = 2*i.val from Nat.zero_add _,show (pair i 1).val = 2*i.val+1 from Nat.add_comm _ _,
    show 2*i.val+1+1=2*(i.val+1) by omega,Mesh.even,Mesh.odd,Mesh.even]
  exact ⟨rfl,rfl,rfl,rfl⟩

def splitAt : State J where
  N := b.N*2
  m j := (b.m j).bisect (x j)
  w j := {
    w := b.cutter x j
    pos := by
      refine b.each_child ?_ ?_
      · intro k;rw [b.cutL];exact (b.divide j k _).1
      · intro k;rw [b.cutR];exact (b.divide j k _).2.1
    total := by
      rw [sum_pairs]
      simp_rw [b.cutL,b.cutR,rightMass,add_sub_cancel]
      exact (b.w j).total
  }
  zero j := by
    refine b.each_child ?_ ?_
    · intro k h
      rw [(b.sides j k x).1,(b.sides j k x).2.1] at h
      exact (b.cutL j k x).trans ((b.divide j k _).2.2.1 h.symm)
    · intro k h
      rw [(b.sides j k x).2.2.1,(b.sides j k x).2.2.2] at h
      exact (b.cutR j k x).trans ((b.divide j k _).2.2.2 h)
theorem pieces :
    let t := b.splitAt x
    t.lo j (pair i 0) = b.lo j i ∧
    t.hi j (pair i 0) = (b.m j).middle (x j) i.val ∧
    t.lo j (pair i 1) = (b.m j).middle (x j) i.val ∧
    t.hi j (pair i 1) = b.hi j i := b.sides j i x

def subdivide : Subdivision b (b.splitAt x) where
  up _ k := (finProdFinEquiv (m := b.N) (n := 2)).symm k |>.1
  left j := by
    refine b.each_child ?_ ?_
    · intro k
      rw [(b.pieces j k x).1]
      simp [pair]
    · intro k
      rw [(b.pieces j k x).2.2.1]
      simp only [pair,Equiv.symm_apply_apply]
      exact ((b.m j).bounds (x j) k).1
  right j := by
    refine b.each_child ?_ ?_
    · intro k
      rw [(b.pieces j k x).2.1]
      simp only [pair,Equiv.symm_apply_apply]
      exact ((b.m j).bounds (x j) k).2
    · intro k
      rw [(b.pieces j k x).2.2.2]
      simp [pair]
  equal j f := by
    change (b.w j).avg f = ∑ k : Fin (b.N*2), b.cutter x j k *
      f (finProdFinEquiv.symm k).1
    rw [sum_pairs]
    apply sum_congr rfl
    intro k _
    rw [b.cutL,b.cutR]
    simp only [pair,Equiv.symm_apply_apply,rightMass]
    ring

theorem weighted_sides (q : Bool) :
    let t := b.splitAt x
    let f := fun a => flag (side (x j) (t.center.u j a) ≠ q)
    (t.w j).w (pair i 0) * f (pair i 0) + (t.w j).w (pair i 1) * f (pair i 1) =
      if q then b.leftMass j i (x j) else b.rightMass j i (x j) := by
  dsimp only
  let t := b.splitAt x
  have a : (t.w j).w (pair i 0) * flag (side (x j) (t.center.u j (pair i 0)) ≠ q) =
      b.leftMass j i (x j) * flag (false ≠ q) := by
    rw [show (t.w j).w (pair i 0) = _ from b.cutL j i x]
    by_cases he : b.leftMass j i (x j) = 0
    · simp [he]
    have hl : b.lo j i ≤ x j := by
      by_contra! h
      exact he ((b.divide j i _).2.2.1 (max_eq_left ((min_le_left _ _).trans h.le)))
    have h := (t.centered j (pair i 0)).2.trans
      ((b.pieces j i x).2.1.le.trans (max_le hl (min_le_left _ _)))
    simp [side,not_lt.mpr h]
  have c : (t.w j).w (pair i 1) * flag (side (x j) (t.center.u j (pair i 1)) ≠ q) =
      b.rightMass j i (x j) * flag (true ≠ q) := by
    rw [show (t.w j).w (pair i 1) = _ from b.cutR j i x]
    by_cases he : b.rightMass j i (x j) = 0
    · simp [he]
    have hr : x j < b.hi j i := by
      by_contra! h
      apply he
      apply (b.divide j i _).2.2.2
      change max (b.lo j i) (min (x j) (b.hi j i)) = _
      rw [min_eq_right h,max_eq_right (b.range j i).2.1]
    have h : x j < t.center.u j (pair i 1) := by
      change x j < ((b.splitAt x).lo j (pair i 1)+(b.splitAt x).hi j (pair i 1))/2
      rw [(b.pieces j i x).2.2.1,(b.pieces j i x).2.2.2]
      have hm : x j ≤ (b.m j).middle (x j) i := le_max_of_le_right (le_min le_rfl hr.le)
      linarith
    simp [side,h]
  rw [a,c]
  cases q <;> simp [flag]

theorem balanced (hx : ∑ i, b.leftMass j i (x j) = 1/2) (q : Bool) :
    let t := b.splitAt x
    (t.w j).avg (fun u => flag (side (x j) (t.center.u j u) ≠ q)) = 1/2 := by
  dsimp only [Law.avg]
  erw [sum_pairs (n := b.N)]
  refine Eq.trans (sum_congr rfl (fun k _ => b.weighted_sides j k x q)) ?_
  cases q
  · simp only [Bool.false_eq_true,↓reduceIte,rightMass,sum_sub_distrib,(b.w j).total,hx]
    norm_num
  · exact hx

end State
end FixedPoint
