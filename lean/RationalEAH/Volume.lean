import RationalEAH.Growth

noncomputable section
namespace PolyOracle.Provider
open Finset
open Matrix Ellipsoid EAH Approx
variable {n : ℕ}
variable {P : Window n} {rows : List (Row n)}
variable {u : Proxy n} {t : ℕ}

def volume (n t : ℕ) :=
  (radius n)^n * Real.exp ((t:ℝ)*(-1/(2*(n:ℝ)+2)))

theorem volume_step : volume n (t+1) =
    volume n t * Real.exp (-1/(2*(n:ℝ)+2)) := by
  rw [volume,volume,Nat.cast_succ,add_mul,one_mul,Real.exp_add,mul_assoc]

theorem exhausted (p : Good P) (h : P.N ≤ t) : volume n t < P.ν^n := by
  have dim := p.dim
  have a : 0 < radius n := by unfold radius;positivity
  refine lt_of_le_of_lt ?_ (decay n a p.gap (volume n) (by simp [volume])
    (fun _ _ => volume_step.le))
  change volume n t ≤ volume n P.N
  unfold volume
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonpos_right (by exact_mod_cast h) (by
      exact div_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity)))) (by positivity)

theorem radius_ok (p : Good P) : 0 < radius n ∧ P.ν ≤ 1 := by
  have d : (1:ℝ) ≤ n := by exact_mod_cast p.dim
  have : 0 < (n:ℝ) := by linarith
  exact ⟨by unfold radius;positivity,(div_le_iff₀ (by positivity : 0 < 4*(n:ℝ))).mpr
    (by linarith [p.fee.2])⟩

theorem at_start (p : Good P) {x y : Fin n → ℝ} (h : P.box.inside x) (k : near P.ν x y) :
    y ∈ body (initial n) := by
  obtain ⟨hr,hν⟩ := radius_ok p
  have b : y ⬝ᵥ y ≤ (radius n)^2 := by
    rw [radius_exact]
    refine (sum_le_sum (s:=univ) (f:=fun i => y i * y i) (g:=fun _ => (9:ℝ)) ?_).trans_eq
      (by simp [mul_comm])
    intro j _
    have l := (p.valid j).1.trans (h j).1
    have r := (h j).2.trans (p.valid j).2.2
    obtain ⟨s,t⟩ := abs_le.mp (k j)
    nlinarith [show -3 ≤ y j by linarith,show y j ≤ 3 by linarith]
  refine ⟨(radius n)⁻¹ • y,?_,?_⟩
  · rw [smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,← mul_assoc,← pow_two,
      inv_pow,inv_mul_le_iff₀ (by positivity),mul_one]
    exact b
  simp [initial,smul_mulVec,hr.ne']

structure Live (P : Window n) (rows : List (Row n)) (t : ℕ) (u : Proxy n) : Prop where
  good : Good P
  count : rows.length ≤ t
  alive : ∃ x, Can P rows x
  shape : ∃ e, Tracks u e ∧ Small t e ∧ |e.A.det| ≤ volume n t ∧
    ∀ x, Can P rows x → ∀ y, near P.ν x y → y ∈ body e

theorem start (p : Good P) : Live P [] 0 (first n) := by
  refine ⟨p,le_rfl,⟨P.box.lo,fun i => ⟨le_rfl,(p.valid i).2.1⟩,by simp⟩,
    initial n,first_tracks p.dim,small_initial p.dim,?_,fun _ h _ => at_start p h.1⟩
  simp [volume,initial,abs_of_pos (pow_pos (radius_ok p).1 _)]

theorem Live.room (a : Live P rows t u) : t < P.N := by
  obtain ⟨e,_,_,v,k⟩ := a.shape
  obtain ⟨x,h⟩ := a.alive
  have r := lower e x a.good.gap (k x h)
  rw [Fintype.card_fin] at r
  exact lt_of_not_ge fun h => (not_le.mpr (exhausted a.good h)) (r.trans v)

theorem Live.push (a : Live P rows t u) {rs : List (Row n)} {g : Fin n → ℚ}
    (nz : ∃ i, g i ≠ 0) (len : rs.length ≤ t+1) (alive : ∃ x, Can P rs x)
    (before : ∀ x, Can P rs x → Can P rows x)
    (safe : ∀ e, Tracks u e → ∀ x, Can P rs x → ∀ y, near P.ν x y →
      gradient g ⬝ᵥ e.c ≤ gradient g ⬝ᵥ y) :
    Live P rs (t+1) (update u g (guard P g)) := by
  obtain ⟨e,h,s,v,k⟩ := a.shape
  obtain ⟨x,b⟩ := a.alive
  haveI : Nonempty (Fin n) := ⟨⟨0,a.good.dim⟩⟩
  obtain ⟨l,r⟩ := conditioned a.good (k x b) nz
  have q : ∃ i, gradient g i ≠ 0 := by simpa [gradient] using nz
  obtain ⟨d,m⟩ := advance_spec e _ q
  rw [Fintype.card_fin] at d
  refine ⟨a.good,len,alive,advance e (gradient g),update_tracks h a.good.dim l r,
    small_update a.good.dim s _,?_,
    fun z hz y hy => m y (k z (before z hz) y hy) (safe e h z hz y hy)⟩
  rw [volume_step]
  exact d.trans (mul_le_mul_of_nonneg_right v (Real.exp_pos _).le)

end PolyOracle.Provider
