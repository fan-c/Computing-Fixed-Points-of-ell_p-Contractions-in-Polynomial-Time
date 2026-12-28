import FixedPoint.PaperRank
import FixedPoint.PaperMargin

noncomputable section
open Finset Real
namespace FixedPoint.One.Paper

variable {J : Type} [Fintype J] [Nonempty J] (P : Input J)

def γ := P.ε / (4*Fintype.card J)


theorem gamma : 0 < (γ P) ∧ (γ P) ≤ 1/2 ∧ (γ P)*Fintype.card J ≤ P.ε/4 := by
  have hd : 1 ≤ (Fintype.card J:ℝ) := by exact_mod_cast Fintype.card_pos
  have hp := P.pos
  rw [γ]
  refine ⟨by positivity,(div_le_iff₀ (by positivity)).mpr (by linarith [P.small]),?_⟩
  field_simp;linarith

def discounted : Map J where
  g := (γ P)
  pos := (gamma P).1
  half := (gamma P).2.1
  G x i := (1-(γ P))*P.F x i
  cube x hx j := ⟨mul_nonneg (by linarith [(gamma P).2.1]) (P.cube x hx j).1,
    mul_le_one₀ (by linarith [(gamma P).1]) (P.cube x hx j).1 (P.cube x hx j).2⟩
  lip x y hx hy := by
    have hp : 0 ≤ 1-(γ P) := by linarith [(gamma P).2.1]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (P.lip x y hx hy) hp)
    simp only [dist₁,← mul_sub,abs_mul,abs_of_nonneg hp,mul_sum];exact le_rfl


theorem tolerance : 0 < γ P*P.τ₀/8 ∧ γ P*P.τ₀/8 ≤ 1/64 := by
  have d : 1 ≤ (Fintype.card J:ℝ) := by exact_mod_cast Fintype.card_pos
  have t : 0 < P.τ₀ := by unfold Input.τ₀;linarith [P.pos]
  have e : γ P ≤ 1/4 := by unfold γ;rw [div_le_iff₀ (by positivity)];linarith [P.small]
  have f : P.τ₀ ≤ 1/2 := by unfold Input.τ₀;linarith [P.small]
  exact ⟨div_pos (mul_pos (gamma P).1 t) (by norm_num),
    by linarith [mul_le_mul e f t.le (by norm_num : 0 ≤ (1/4:ℝ))]⟩

def plan : Plan where
  d := Fintype.card J
  δ := γ P * P.τ₀/8
  nat := ⟨_,rfl⟩
  dim := by exact_mod_cast Fintype.card_pos
  pos := (tolerance P).1
  small := (tolerance P).2

/-- Y is the discounted reply. e = d Δ. -/
structure Feed (P : Input J) where
  Y : (J → ℝ) → J → ℝ
  e : ℝ
  safe : (plan P).Safe e
  cube : ∀ x, InCube x → InCube (Y x)
  close : ∀ x, InCube x → dist₁ (Y x) ((discounted P).G x) ≤ 2*e

def exact : Feed P where
  Y := (discounted P).G
  e := 0
  safe := ⟨le_rfl,by rw [mul_zero];exact mul_nonneg (plan P).step.1.le ((plan P).gap_pos _).le,
    by rw [mul_zero]; exact (plan P).pos.le⟩
  cube := (discounted P).cube
  close _ _ := by simp [dist₁]

variable {P} (Y : Feed P) (w : J → Axis)

def physical (z : J → ℝ) (j : J) :=
  ((w j).inverse (clip z j) (clipped z j)).val

omit [Fintype J] [Nonempty J] in
theorem physical_cube (z : J → ℝ) : InCube (physical w z) :=
  fun j => ((w j).inverse (clip z j) (clipped z j)).property.1

omit [Fintype J] [Nonempty J] in
theorem rank_exact (z : J → ℝ) (j : J) :
    (w j).rank (physical w z j) = clip z j :=
  ((w j).inverse (clip z j) (clipped z j)).property.2

omit [Nonempty J] in
theorem metric (z v : J → ℝ) :
    2*dist₁ (clip z) (clip v) = dist₁ (physical w z) (physical w v) +
      dist₁ (fun j => (w j).F (physical w z j)) (fun j => (w j).F (physical w v j)) := by
  unfold dist₁
  rw [mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  rw [← rank_exact w z j,← rank_exact w v j]
  exact (w j).exact_metric _ _

theorem perturbed (x y : J → ℝ) (hx : InCube x) (hy : InCube y) :
    dist₁ (Y.Y x) (Y.Y y) ≤ dist₁ x y + 4*Y.e := by
  let f := (discounted P).G
  have h := triangle (f x) (f y) (Y.Y y)
  rw [symm (f y)] at h
  have d : 0 ≤ dist₁ x y := sum_nonneg fun _ _ => abs_nonneg _
  have e : dist₁ (f x) (f y) ≤ dist₁ x y :=
    ((discounted P).lip x y hx hy).trans (mul_le_of_le_one_left d (by linarith [(discounted P).pos]))
  unfold f at *
  linarith [Y.close x hx,Y.close y hy,triangle (Y.Y x) ((discounted P).G x) (Y.Y y)]

def transformed : Operator J where
  eval z j := ((w j).F (physical w z j) + Y.Y (physical w z) j)/2
  cube z j := by
    have x := physical_cube w z
    obtain ⟨p,q⟩ := Y.cube _ x j
    constructor <;> linarith [(w j).mono (x j).1,(w j).mono (x j).2,(w j).zero,(w j).one]
  tolerance := Y.e
  lip z v := by
    let x := physical w z
    let y := physical w v
    have b := perturbed Y x y (physical_cube w z) (physical_cube w v)
    have h (j : J) : 2*|((w j).F (x j)+Y.Y x j)/2-((w j).F (y j)+Y.Y y j)/2| ≤
        |(w j).F (x j)-(w j).F (y j)| + |Y.Y x j-Y.Y y j| := by
      nth_rw 1 [← abs_of_pos (show (0:ℝ)<2 by norm_num)]
      rw [← abs_mul,
        show (2:ℝ)*(((w j).F (x j)+Y.Y x j)/2-((w j).F (y j)+Y.Y y j)/2) =
         ((w j).F (x j)-(w j).F (y j)) + (Y.Y x j-Y.Y y j) by ring]
      exact abs_add_le _ _
    have u := sum_le_sum (s := univ) fun j _ => h j
    rw [← mul_sum,sum_add_distrib] at u
    have m := metric w z v
    have l := clip_lip z v
    unfold dist₁ at *
    dsimp only [x,y] at *
    linarith

theorem eval_eq (z : J → ℝ) (j : J) :
    (transformed Y w).eval z j-z j =
      (Y.Y (physical w z) j-physical w z j)/2+(clip z j-z j) := by
  have h := rank_exact w z j
  unfold Axis.rank at h
  simp only [transformed]
  linarith

end FixedPoint.One.Paper
