import FixedPoint.Sparsify
import FixedPoint.Standard

/-! The signed-shift LP in the Manhattan norm. The feasibility proof
works with a fixed rounded evaluator satisfying an ℓ₁ error bound. -/
noncomputable section
open Finset
namespace FixedPoint.One

variable {J A : Type} [Fintype J] [Fintype A]

def dist₁ (x y : J → ℝ) := ∑ i, |x i-y i|
def unit (x : ℝ) := max 0 (min 1 x)
def clip (x : J → ℝ) (i : J) := unit (x i)

omit [Fintype J] in
theorem clipped (x : J → ℝ) : InCube (clip x) :=
  fun _ => ⟨le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩

theorem unit_lip (x y : ℝ) : |unit x-unit y| ≤ |x-y| := by
  simp only [unit,min_def,max_def,abs_le]
  split_ifs <;> constructor <;> linarith [(abs_le.mp (le_refl |x-y|)).1,
    (abs_le.mp (le_refl |x-y|)).2]

theorem clip_lip (x y : J → ℝ) : dist₁ (clip x) (clip y) ≤ dist₁ x y :=
  sum_le_sum fun _ _ => unit_lip _ _

theorem triangle (x y z : J → ℝ) : dist₁ x z ≤ dist₁ x y + dist₁ y z := by
  unfold dist₁
  rw [← sum_add_distrib]
  exact sum_le_sum fun i _ => abs_sub_le _ _ _

theorem symm (x y : J → ℝ) : dist₁ x y = dist₁ y x := by simp [dist₁,abs_sub_comm]

theorem dp_one (x y : J → ℝ) : dp 1 x y = dist₁ x y := by simp [dp,dist₁]

/-- A strict contraction with a specified gap. -/
structure Map (J : Type) [Fintype J] where
  G : (J → ℝ) → J → ℝ
  g : ℝ
  pos : 0 < g
  half : g ≤ 1/2
  cube : ∀ x, InCube x → InCube (G x)
  lip : ∀ x y, InCube x → InCube y → dist₁ (G x) (G y) ≤ (1-g)*dist₁ x y

structure Oracle (G : Map J) (h δ : ℝ) where
  eval : (J → ℝ) → J → ℝ
  ν : ℝ
  hs : ν ≤ G.g*h/8
  hd : ν ≤ δ/8
  cube : ∀ z, InCube (eval z)
  error : ∀ z, dist₁ (eval z) (G.G (clip z)) ≤ ν

variable {G : Map J} {h δ : ℝ} (o : Oracle G h δ)

theorem Oracle.lip (x y : J → ℝ) :
    dist₁ (o.eval x) (o.eval y) ≤ (1-G.g)*dist₁ x y + 2*o.ν := by
  have h₁ := (G.lip _ _ (clipped x) (clipped y)).trans
    (mul_le_mul_of_nonneg_left (clip_lip x y) (by linarith [G.half]))
  have h₂ := triangle (G.G (clip x)) (G.G (clip y)) (o.eval y)
  rw [symm (G.G (clip y)) (o.eval y)] at h₂
  linarith [o.error x,o.error y,triangle (o.eval x) (G.G (clip x)) (o.eval y)]

def gap (g t : ℝ) := 1-t*(1-g)
def next (d g h t : ℝ) := min 1 (t+h*gap g t/(4*d))

theorem gap_ge {g t : ℝ} (hg : g ≤ 1/2) (ht : t ≤ 1) : g ≤ gap g t := by
  unfold gap; nlinarith [mul_nonneg (sub_nonneg.mpr ht) (show 0 ≤ 1-g by linarith)]

theorem next_spec {d g h t : ℝ} (hd : 1 ≤ d) (hg : 0 < g) (hg' : g ≤ 1/2)
    (hh : 0 < h) (hh' : h ≤ 1) (ht : t ≤ 1) :
    t ≤ next d g h t ∧ next d g h t ≤ 1 ∧
      d*(next d g h t-t) ≤ h*gap g (next d g h t)/3 := by
  have hk := hg.trans_le (gap_ge hg' ht)
  have hd' : 0 < d := by linarith
  have hl : t ≤ next d g h t := le_min ht (le_add_of_nonneg_right (by positivity))
  have hu : next d g h t-t ≤ h*gap g t/(4*d) :=
    sub_le_iff_le_add'.mpr (min_le_right _ _)
  have hv := (le_div_iff₀ (by positivity : 0 < 4*d)).mp hu
  have he : next d g h t-t ≤ gap g t/4 := by
    linarith [mul_le_of_le_one_left hk.le hh',
      mul_le_mul_of_nonneg_right hd (sub_nonneg.mpr hl)]
  have hb : 3*gap g t ≤ 4*gap g (next d g h t) := by
    unfold gap at he ⊢;nlinarith [mul_nonneg hg.le (sub_nonneg.mpr hl)]
  exact ⟨hl,min_le_left _ _,by linarith [mul_le_mul_of_nonneg_left hb hh.le]⟩

abbrev Sign (J : Type) := J × Bool
def sgn (b : Bool) : ℝ := if b then 1 else -1

variable [DecidableEq J]
def dir (s : Sign J) (j : J) := if s.1 = j then sgn s.2 else 0
def move (h : ℝ) (z : J → ℝ) (s : Sign J) (j : J) := z j+h*dir s j

theorem moved {h : ℝ} (hh : 0 < h) (z : J → ℝ) (s : Sign J) :
    dist₁ (move h z s) z = h := by
  rcases s with ⟨i,b⟩
  cases b <;> simp [dist₁,move,dir,sgn,mul_ite,abs_of_pos hh,apply_ite abs]

def residual (t : ℝ) (z : J → ℝ) (j : J) := t*o.eval z j-z j
def balanced (t : ℝ) (μ : Law A) (z : A → J → ℝ) :=
  ∀ j, μ.avg (fun i => residual o t (z i) j) = 0

omit [DecidableEq J] in
theorem dual_bound {d : ℝ} (u : J → ℝ) (hu : ∀ j, |u j| ≤ d) (x y : J → ℝ) :
    ∑ j, (x j-y j)*u j ≤ dist₁ x y*d := by
  rw [dist₁,sum_mul]
  apply sum_le_sum
  intro i _
  exact (le_abs_self _).trans (by rw [abs_mul];gcongr;exact hu i)

variable [Nonempty J]

theorem direction (u : J → ℝ) : ∃ s : Sign J,
    (∀ j, |u j| ≤ |u s.1|) ∧ (∑ j, dir s j*u j) = |u s.1| := by
  obtain ⟨j,_,hm⟩ := exists_max_image univ (fun j => |u j|) univ_nonempty
  refine ⟨(j,decide (0 ≤ u j)),fun i => hm i (mem_univ _),?_⟩
  rcases le_or_gt 0 (u j) with h|h
  · simp [dir,sgn,h,ite_mul,abs_of_nonneg h]
  · simp [dir,sgn,h.not_ge,ite_mul,abs_of_neg h]

theorem shift_LP (hh : 0 < h) (hh' : h ≤ 1) (μ : Law A) (z : A → J → ℝ)
    {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) (bal : balanced o t μ z) :
    let T := next (Fintype.card J) G.g h t
    ∃ π : Law (Sign J), ∀ j, π.avg (fun s =>
      μ.avg (fun i => residual o T (move h (z i) s) j)) = 0 := by
  intro T
  refine Law.feasible (fun s j => μ.avg (fun i => residual o T (move h (z i) s) j)) ?_
  intro u
  obtain ⟨s,hu,he⟩ := direction u
  have hd : 1 ≤ (Fintype.card J:ℝ) := by exact_mod_cast Fintype.card_pos
  obtain ⟨hl,hr,hb⟩ := next_spec hd G.pos G.half hh hh' ht'
  change t ≤ T at hl
  change T ≤ 1 at hr
  change _ * (T-t) ≤ h*gap G.g T/3 at hb
  have hT := ht.trans hl
  have hle (i : A) :
      ∑ j, (residual o T (move h (z i) s) j - residual o t (z i) j)*u j ≤ 0 := by
    let v := move h (z i) s
    have h₁ := o.lip v (z i)
    rw [show dist₁ v (z i) = h from moved hh _ _] at h₁
    have h₂ : dist₁ (o.eval (z i)) 0 ≤ (Fintype.card J:ℝ) := by
      simpa [dist₁] using (sum_le_sum (s := univ) (g := fun _ : J => (1:ℝ))
        (fun j _ => show |o.eval (z i) j - (0:J → ℝ) j| ≤ 1 by
          simpa [abs_of_nonneg (o.cube (z i) j).1] using (o.cube (z i) j).2))
    have hv : T*dist₁ (o.eval v) (o.eval (z i)) + (T-t)*dist₁ (o.eval (z i)) 0 ≤ h := by
      have ha := mul_le_mul_of_nonneg_left h₁ hT
      have hc := mul_le_mul_of_nonneg_left h₂ (sub_nonneg.mpr hl)
      have hν := (o.error (z i))
      have hn : 0 ≤ o.ν := le_trans (sum_nonneg (fun _ _ => abs_nonneg _)) hν
      have hk := mul_le_mul_of_nonneg_left (gap_ge G.half hr) hh.le
      unfold gap at hb hk
      linarith [mul_le_of_le_one_left hn hr,o.hs,mul_pos G.pos hh]
    have eq (j) : (residual o T (move h (z i) s) j - residual o t (z i) j)*u j =
        T*((o.eval v j-o.eval (z i) j)*u j)+(T-t)*((o.eval (z i) j-(0:J → ℝ) j)*u j)-
          h*(dir s j*u j) := by
      unfold residual; change (T*o.eval v j - (z i j + h*dir s j) - _) * _ = _
      rw [Pi.zero_apply];ring
    simp_rw [eq]
    rw [sum_sub_distrib,sum_add_distrib,← mul_sum,← mul_sum,← mul_sum,he]
    linarith [mul_le_mul_of_nonneg_left (dual_bound u hu (o.eval v) (o.eval (z i))) hT,
      mul_le_mul_of_nonneg_left (dual_bound u hu (o.eval (z i)) 0) (sub_nonneg.mpr hl),
      mul_le_mul_of_nonneg_right hv (abs_nonneg (u s.1))]
  refine ⟨s,?_⟩
  unfold balanced at bal
  have hm := μ.le hle
  simpa only [Law.sum,Law.right,Law.sub,bal,sub_zero] using hm

end FixedPoint.One
