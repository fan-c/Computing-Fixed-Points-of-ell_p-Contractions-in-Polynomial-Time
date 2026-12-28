import FixedPoint.Trim

/-! Explicit precision choices, stopping, trimming, and the inner theorem. -/
noncomputable section
open Finset Real
namespace FixedPoint.One
variable {J : Type} [Fintype J] [Nonempty J] [DecidableEq J]

def Dyadic (x : J → ℝ) := ∃ n : ℕ, ∀ j, ∃ m : ℕ, x j = (m:ℝ)/(2:ℝ)^n

def roundTo (n : ℕ) (x : J → ℝ) (j : J) := (⌊(2:ℝ)^n*x j⌋₊ : ℝ)/(2:ℝ)^n

omit [Nonempty J] [DecidableEq J] in
theorem round_spec (n : ℕ) {x : J → ℝ} (hx : InCube x) :
    Dyadic (roundTo n x) ∧ InCube (roundTo n x) ∧
    dist₁ (roundTo n x) x ≤ (Fintype.card J:ℝ)*(1/2:ℝ)^n := by
  have lo (i) : roundTo n x i ≤ x i := by
    rw [roundTo,div_le_iff₀ (by positivity),mul_comm (x i)]
    exact Nat.floor_le (mul_nonneg (by positivity) (hx i).1)
  refine ⟨⟨n,fun _ => ⟨_,rfl⟩⟩,fun i => ⟨by unfold roundTo;positivity,(lo i).trans (hx i).2⟩,?_⟩
  refine (sum_le_sum (g := fun _ => (1/2:ℝ)^n) (s := univ) (fun i _ => ?_)).trans_eq (by simp)
  rw [abs_of_nonpos (sub_nonpos.mpr (lo i)),neg_sub,roundTo,div_pow,one_pow,
      sub_le_iff_le_add,← add_div,le_div_iff₀ (by positivity)]
  linarith [Nat.lt_floor_add_one ((2:ℝ)^n * x i)]

omit [DecidableEq J] in
theorem rounded {x : J → ℝ} (hx : InCube x) {δ : ℝ} (hp : 0 < δ) :
    ∃ y : J → ℝ, Dyadic y ∧ InCube y ∧ dist₁ y x ≤ δ := by
  have hd : 0 < (Fintype.card J:ℝ) := by exact_mod_cast Fintype.card_pos
  obtain ⟨hy,hc,he⟩ := round_spec (Params.degree (δ/Fintype.card J)) hx
  exact ⟨_,hy,hc,he.trans ((le_div_iff₀' hd).mp (Params.degree_ok (div_pos hp hd)))⟩

variable {G : Map J} {h δ : ℝ}

def evaluator (G : Map J) (h δ : ℝ) (hh : 0 < h) (hd : 0 < δ) : Oracle G h δ := by
  let ν := min (G.g*h/8) (δ/8)
  let n := Params.degree (ν/Fintype.card J)
  have hd' : 0 < (Fintype.card J:ℝ) := by exact_mod_cast Fintype.card_pos
  have hp : 0 < ν := lt_min (div_pos (mul_pos G.pos hh) (by norm_num)) (by positivity)
  exact ⟨fun x => roundTo n (G.G (clip x)),ν,min_le_left _ _,min_le_right _ _,
    fun x => (round_spec n (G.cube _ (clipped x))).2.1,
    fun x => (round_spec n (G.cube _ (clipped x))).2.2.trans
      ((le_div_iff₀' hd').mp (Params.degree_ok (div_pos hp hd')))⟩

structure Config (d g δ : ℝ) where
  D : ℝ
  β : ℝ
  α : ℝ
  h : ℝ
  N : ℕ
  large : 1 ≤ D
  beta : 0 < β
  beta_le : β ≤ 1
  alpha : 0 < α
  small : (d+1)*α ≤ 1/2
  tail : (d+1)*α*(d+D) ≤ δ/8
  pos : 0 < h
  le : h ≤ 1
  steps : 8*d*log (1/g) < N*h
  max : N*h ≤ D
  cost : (N:ℝ)*β^2 + 2*d*log (1/α) ≤ (log (1+β)/h)*(1/8)

def config (d g δ : ℝ) (hd : 1 ≤ d) (hp : 0 < g) (hg : g ≤ 1/2)
    (hδ : 0 < δ) (hδ' : δ ≤ 1) : Config d g δ := by
  let D := 16*d*(1+log (1/g))
  have hlog : 0 ≤ log (1/g) := Real.log_nonneg ((one_le_div hp).mpr (by linarith))
  have hD : 1 ≤ D := by unfold D;nlinarith
  have hpD : 0 < D := by linarith
  let β := 1/(32*D)
  have hb : 0 < β := by unfold β;positivity
  have hb' : β ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  let α := δ/(8*(d+D)*(d+1))
  have ha : 0 < α := by unfold α;positivity
  have ht : (d+1)*α*(d+D) = δ/8 := by unfold α;field_simp
  have hs : (d+1)*α ≤ 1/2 := by nlinarith [mul_pos (show 0 < d+1 by positivity) ha]
  have ha' : α ≤ 1 := by nlinarith
  let L := 1+log (1/α)
  have hl : 1 ≤ L := le_add_of_nonneg_right (Real.log_nonneg ((one_le_div ha).mpr ha'))
  have hl' : 0 < L := by linarith
  let h := (1/2:ℝ)^Params.degree (β/(64*d*L))
  have hh : 0 < h := by unfold h;positivity
  have hh' : h ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hh₁ : h*(64*d*L) ≤ β := (le_div_iff₀ (by positivity)).mp (Params.degree_ok (by positivity))
  let N := ⌊D/h⌋₊
  have hN : N*h ≤ D := (le_div_iff₀ hh).mp (Nat.floor_le (div_pos hpD hh).le)
  refine ⟨D,β,α,h,N,hD,hb,hb',ha,hs,ht.le,hh,hh',?_,hN,?_⟩
  · have hN' : D < ((N:ℝ)+1)*h := (div_lt_iff₀ hh).mp (Nat.lt_floor_add_one _)
    unfold D at hN';nlinarith
  · have h₁ : β/2 ≤ log (1+β) := by
      have hlb := Real.log_le_sub_one_of_pos (inv_pos.mpr (show 0 < 1+β by positivity))
      rw [Real.log_inv] at hlb
      have he : (1+β)⁻¹ ≤ 1-β/2 := by
        rw [inv_le_iff_one_le_mul₀ (by positivity)];nlinarith
      linarith
    have he : D*β = 1/32 := by unfold β;field_simp
    have hc := mul_le_mul_of_nonneg_right hN (sq_nonneg β)
    rw [div_mul_eq_mul_div,le_div_iff₀ hh]
    unfold L at hh₁
    linarith [congrArg (fun x => x * β) he,mul_pos hh (show 0 < d by linarith)]

def trimmed (c : Cloud J) (ν : Law c.A) : Cloud J :=
  {A := ν.Support, μ := ν.onSupport, z := fun i => clip (c.z i.val)}

def Produced (k : Config (Fintype.card J) G.g δ) (o : Oracle G k.h δ) (b : Cloud J) :=
  ∃ (n : ℕ) (c : Cloud J) (ν : Law c.A), n ≤ k.N ∧ OK o k.β n 1 c ∧ b = trimmed c ν ∧
      (∀ i, 0 < ν.w i ↔ k.α ≤ c.μ.w i) ∧
      ∃ p : ℝ, 0 < p ∧ ∀ f : c.A → ℝ, p * ν.avg f =
        ∑ i, (if k.α ≤ c.μ.w i then c.μ.w i else 0) * f i

def Generated (G : Map J) (δ : ℝ) (b : Cloud J) :=
  ∃ (k : Config (Fintype.card J) G.g δ) (o : Oracle G k.h δ), Produced k o b

theorem balance_using (hd : 0 < δ) (k : Config (Fintype.card J) G.g δ) (o : Oracle G k.h δ) :
    ∃ b : Cloud J, Produced k o b ∧ Concentrated G δ b := by
  obtain ⟨n,hn,c,hc⟩ := finish o k.pos k.le k.beta k.N k.steps
  have hcard : (Fintype.card c.A:ℝ) ≤ (Fintype.card J:ℝ)+1 := by exact_mod_cast hc.small
  have hα := mul_le_mul_of_nonneg_right hcard k.alpha.le
  obtain ⟨ν,p,hp,hp',hν,eq⟩ := condition c.μ k.alpha (by linarith [k.small])
  refine ⟨trimmed c ν,⟨n,c,ν,hn,hc,rfl,fun i => ⟨hν i,fun hi => ?_⟩,p,hp,eq⟩,?_⟩
  · classical
    have e := eq (fun j => if j = i then 1 else 0)
    simp [Law.avg,mul_ite,hi] at e
    exact pos_of_mul_pos_right (e.symm ▸ k.alpha.trans_le hi) hp.le
  refine ⟨(Fintype.card_subtype_le _).trans hc.small,fun _ => clipped _,?_,?_⟩
  · intro u v
    have hr : 0 < log (1+k.β)/k.h :=
      div_pos (Real.log_pos (by linarith [k.beta])) k.pos
    apply le_of_mul_le_mul_left _ hr
    refine (widths c.μ c.z hr k.alpha (fun j => (u j).val) (fun j => (v j).val)
      (fun j => hν _ (u j).property) (fun j => hν _ (v j).property)).trans ?_
    exact (add_le_add (hc.bound.trans (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr hn) (sq_nonneg _))) le_rfl).trans k.cost
  · intro s hs comp
    have hx := (mul_le_mul_of_nonneg_right hα
      (show 0 ≤ (Fintype.card J:ℝ)+k.D by linarith [k.large])).trans k.tail
    have hz (i) := (hc.range i).trans
      ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn) k.pos.le).trans k.max)
    have hb := trunc_balance o k.alpha eq (by linarith [k.small]) (by linarith [k.large])
      hd hx c.z hz hc.bal s hs
    apply (ν.onSupport.mono (fun i => compare o hs (c.z i.val) (comp i))).trans
    rw [Law.add,Law.const]
    have he : ν.onSupport.avg (fun i => ∑ j, residual o 1 (c.z i.val) j*s j) =
        ν.avg (fun i => ∑ j, residual o 1 (c.z i) j*s j) := ν.sum_support (fun i => ∑ j, residual o 1 (c.z i) j*s j)
    rw [he]
    linarith [o.hd]

theorem balance (G : Map J) (hd : 0 < δ) (hl : δ ≤ 1) :
    ∃ b : Cloud J, Generated G δ b ∧ Concentrated G δ b := by
  have hJ : 1 ≤ (Fintype.card J:ℝ) := by exact_mod_cast Fintype.card_pos
  let k := config _ _ _ hJ G.pos G.half hd hl
  let o := evaluator G k.h δ k.pos hd
  obtain ⟨c,h,g⟩ := balance_using hd k o
  exact ⟨c,⟨k,o,h⟩,g⟩

end FixedPoint.One
