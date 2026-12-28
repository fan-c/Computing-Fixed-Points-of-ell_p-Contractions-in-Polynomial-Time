import FixedPoint.PaperBox

noncomputable section
open Finset Real
namespace FixedPoint.One.Paper

variable {J : Type} [Fintype J] [Nonempty J] {P : Input J}
  {Y : Feed P} {w : J → Axis} (b : Group (transformed Y w) (plan P))

theorem accept (Y : Feed P) {x : J → ℝ} (hx : InCube x) (res : dist₁ (Y.Y x) x ≤ P.τ₀ + 2*Y.e) :
    dist₁ (P.F x) x ≤ P.ε := by
  apply (triangle _ ((discounted P).G x) _).trans
  have h : dist₁ (P.F x) ((discounted P).G x) ≤ (γ P) * Fintype.card J := by
    refine (sum_le_sum (s := univ) (g := fun _ => (γ P)) (fun j _ => ?_)).trans_eq (by simp [mul_comm])
    change |P.F x j-(1-(γ P))*P.F x j| ≤ (γ P)
    rw [show P.F x j-(1-(γ P))*P.F x j = (γ P)*P.F x j by ring,
      abs_of_nonneg (mul_nonneg (gamma P).1.le (P.cube x hx j).1)]
    exact mul_le_of_le_one_right (gamma P).1.le (P.cube x hx j).2
  have f := Y.close x hx
  rw [symm] at f
  have t := Y.safe.2.2
  change 16*Y.e ≤ γ P * P.τ₀ / 8 at t
  have a := (gamma P).2.1
  unfold Input.τ₀ at t res
  nlinarith [(gamma P).2.2,P.pos,triangle ((discounted P).G x) (Y.Y x) x]

namespace Group

def missed := ∀ i, P.τ₀ + 2*Y.e < dist₁ (Y.Y (b.x i)) (b.x i)

theorem witness (s : J → ℝ) (hs : ∀ j, |s j| ≤ 1)
    (hc : ∀ i, compatible (clip (b.c.z i)) s) :
    ∃ i, (∑ j, (Y.Y (b.x i) j-b.x i j)*s j) + 2*Y.e ≤ 2*(plan P).δ := by
  obtain ⟨i,_,hi⟩ := b.c.μ.exists_le
    (fun i => ∑ j,residual (transformed Y w) 1 (b.c.z i) j*s j)
  have he := (add_le_add hi (le_refl Y.e)).trans (b.test s hs)
  refine ⟨i,?_⟩
  change (∑ j,residual (transformed Y w) 1 (b.c.z i) j*s j) + Y.e ≤ _ at he
  have l : (∑ j,(Y.Y (b.x i) j-b.x i j)*s j) ≤
      2*(∑ j,residual (transformed Y w) 1 (b.c.z i) j*s j) := by
    rw [mul_sum]
    apply sum_le_sum
    intro j _
    rw [residual,one_mul,eval_eq]
    unfold x
    linarith [clip_sign (hc i) j]
  linarith

theorem progress (hb : b.missed) (v : J → ℝ) (hv : InCube v) (hf : (discounted P).G v = v) :
    ∃ j, (target P v hv j).inside (b.box j) := by
  by_contra! h
  choose y s hl hr hs ha using fun j => b.avoid j _ (h j)
  have near : dist₁ y v ≤ (plan P).δ := by
    refine le_trans (sum_le_sum (s := univ) (g := fun _ => ρ P) (fun j _ => ?_))
      (by rw [sum_const,nsmul_eq_mul,card_univ,(radius P).2.2])
    have low : v j-ρ P ≤ y j := (le_max_right _ _).trans (hl j)
    have high : y j ≤ v j+ρ P := (hr j).trans (min_le_right _ _)
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  obtain ⟨i,hi⟩ := b.witness s hs (fun i j => (ha j i).2)
  let x := b.x i
  let g := (discounted P).G x
  have lip : dist₁ g v ≤ (1-γ P)*dist₁ x v := by
    have t := (discounted P).lip x v (b.cube i) hv
    rw [hf] at t
    exact t
  have add : dist₁ y x = (∑ j,(y j-Y.Y x j)*s j) + ∑ j,(Y.Y x j-x j)*s j := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun j _ => by
      rw [← add_mul,sub_add_sub_cancel]; exact (ha j i).1.symm
  have dl := dual_bound s hs y (Y.Y x)
  rw [mul_one] at dl
  have err : dist₁ (Y.Y x) g ≤ 2*Y.e := Y.close _ (b.cube i)
  have hvx := triangle x y v
  rw [symm x y] at hvx
  have hy := triangle y v (Y.Y x)
  rw [symm v (Y.Y x)] at hy
  have bound : γ P * dist₁ x v ≤ 4*(plan P).δ := by
    change (∑ j,(Y.Y x j-x j)*s j) + 2*Y.e ≤ _ at hi
    linarith [triangle (Y.Y x) g v]
  have close : dist₁ x v ≤ P.τ₀/2 := by
    apply le_of_mul_le_mul_left _ (gamma P).1
    change γ P * dist₁ x v ≤ 4*(γ P * P.τ₀ /8) at bound
    linarith
  have e := triangle g v x
  rw [symm v x] at e
  apply (not_le.mpr (hb i))
  change dist₁ (Y.Y x) x ≤ _
  linarith [triangle (Y.Y x) g x,mul_nonneg (gamma P).1.le
    (show 0 ≤ dist₁ x v from sum_nonneg fun _ _ => abs_nonneg _)]

end Group

end FixedPoint.One.Paper
