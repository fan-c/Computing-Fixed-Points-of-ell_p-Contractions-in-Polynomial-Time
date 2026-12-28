import FixedPoint.OneResult

/-! Access to the original map through dyadic queries. We allow any answer
within the requested error in each coordinate. One evaluation of the
transformed residual uses a single call at the rounded inverse rank. -/
noncomputable section
open Finset
namespace FixedPoint.One
variable {J : Type} [Fintype J] [Nonempty J] {P : Input J}

structure Evaluator (P : Input J) where
  read : ℕ → (J → ℝ) → J → ℝ
  error : ∀ n x, Dyadic x → InCube x → ∀ j, |read n x j-P.F x j| ≤ (1/2:ℝ)^n

def bits (d : ℕ) (δ : ℝ) := Params.degree (δ/(4*d))

theorem bits_ok {δ : ℝ} (hd : 0 < δ) :
    (Fintype.card J:ℝ)*(1/2:ℝ)^bits (Fintype.card J) δ ≤ δ/4 := by
  have h : 0 < (Fintype.card J:ℝ) := by exact_mod_cast Fintype.card_pos
  have ht := Params.degree_ok (show 0 < δ/(4*(Fintype.card J:ℝ)) by positivity)
  rw [le_div_iff₀ (by positivity)] at ht
  unfold bits
  linarith

omit [Nonempty J] [Fintype J] in
theorem clip_id {x : J → ℝ} (h : InCube x) : clip x = x := by
  funext j
  exact (congrArg (max 0) (min_eq_right (h j).2)).trans (max_eq_right (h j).1)

namespace Evaluator
variable (a : Evaluator P)
def value (δ : ℝ) (x : J → ℝ) (j : J) :=
  let n := bits (Fintype.card J) δ
  (1-P.γ)*a.read n (roundTo n x) j

theorem approx {δ : ℝ} (hd : 0 < δ) {x : J → ℝ} (hx : InCube x) :
    dist₁ (a.value δ x) (P.discounted.G x) ≤ δ/2 := by
  let n := bits (Fintype.card J) δ
  let y := roundTo n x
  obtain ⟨hy,cy,ey⟩ := round_spec n hx
  have e : dist₁ (a.value δ x) (P.discounted.G y) ≤ (Fintype.card J:ℝ)*(1/2:ℝ)^n := by
    refine (sum_le_sum (s := univ) (g := fun _ => (1/2:ℝ)^n) (fun j _ => ?_)).trans_eq
      (by simp)
    change |(1-P.γ)*a.read n y j-(1-P.γ)*P.F y j| ≤ _
    rw [← mul_sub,abs_mul,abs_of_nonneg (by linarith [P.gamma.2.1] : 0 ≤ 1-P.γ)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (by linarith [P.gamma.1])).trans
      (a.error n y hy cy j)
  have f := P.discounted.lip y x cy hx
  have h : 0 ≤ dist₁ y x := sum_nonneg fun _ _ => abs_nonneg _
  have b : (Fintype.card J:ℝ)*(1/2:ℝ)^n ≤ δ/4 := bits_ok hd
  apply (triangle _ (P.discounted.G y) _).trans
  change dist₁ y x ≤ _ at ey
  linarith [mul_nonneg P.discounted.pos.le h]

theorem test {τ : ℝ} (ht : 0 < τ) {x : J → ℝ} (hx : InCube x) :
    |dist₁ (a.value (τ/4) x) x - dist₁ (P.discounted.G x) x| ≤ τ/8 := by
  let y := a.value (τ/4) x
  let z := P.discounted.G x
  have e : dist₁ y z ≤ τ/4/2 := a.approx (by positivity) hx
  have g := triangle z y x
  rw [symm z y] at g
  change |dist₁ y x - dist₁ z x| ≤ _
  rw [abs_le]
  constructor <;> linarith [triangle y z x]

variable {m : ℕ} [NeZero m] (p : J → Law (Fin m))
def raw (η : ℝ) (u : J → ℝ) (j : J) :=
  u j + (a.value η (physical p u) j-physical p u j)/2
def query (η : ℝ) (z : J → ℝ) :=
  roundTo (bits (Fintype.card J) η) (clip (a.raw p η (clip z)))

theorem transformed_error {η : ℝ} (he : 0 < η) (z : J → ℝ) :
    dist₁ (a.query p η z) ((transformed P.discounted p).G (clip z)) ≤ η := by
  let u := clip z
  let v := transform P.discounted p u
  have hu := clipped z
  have hv : InCube v := transformed_inside _ _ _ hu
  have h : dist₁ (a.raw p η u) v =
      dist₁ (a.value η (physical p u)) (P.discounted.G (physical p u))/2 := by
    unfold dist₁
    rw [Finset.sum_div]
    apply sum_congr rfl
    intro j _
    dsimp [raw,v,transform]
    rw [show u j + (a.value η (physical p u) j-physical p u j)/2 -
          (u j + (P.discounted.G (physical p u) j-physical p u j)/2) =
        (a.value η (physical p u) j-P.discounted.G (physical p u) j)/2 by ring,
        abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
  have hc := clip_lip (a.raw p η u) v
  rw [clip_id hv,h] at hc
  have hq : dist₁ (a.query p η z) (clip (a.raw p η u)) ≤ η/4 :=
    (round_spec _ (clipped _)).2.2.trans (bits_ok he)
  change dist₁ (a.query p η z) v ≤ η
  apply (triangle _ (clip (a.raw p η u)) _).trans
  have c := a.approx he (phys_cube p (show InCube u from hu))
  linarith

def oracle {h δ : ℝ} (hh : 0 < h) (hd : 0 < δ) :
    Oracle (transformed P.discounted p) h δ := by
  let G := transformed P.discounted p
  let η := min (G.g*h/8) (δ/8)
  have hp : 0 < η := lt_min (div_pos (mul_pos G.pos hh) (by norm_num)) (by positivity)
  exact ⟨a.query p η,η,min_le_left _ _,min_le_right _ _,
    fun _ => (round_spec _ (clipped _)).2.1,a.transformed_error p hp⟩

end Evaluator
end FixedPoint.One
