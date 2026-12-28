import FixedPoint.OpHeadline

noncomputable section
open Finset
namespace FixedPoint.Tariff

open One.Paper RatGame

/-- Unsigned numerator and denominator both fit in B+1 bits.
This is an interface bound, independent of the true real map. -/
def Dyadic (B : ℕ) (x : ℝ) :=
  ∃ i : ℕ, i ≤ 2^B ∧ x = (i:ℝ)/2^B

theorem binary_size (B : ℕ) {x : ℝ} (h : x ∈ Set.Icc (0:ℝ) 1) :
    Dyadic B (Grid.round B x) := by
  obtain ⟨a,_,i,e⟩ := Grid.spec B h
  refine ⟨i,?_,e⟩
  have w := a.2
  rw [e,div_le_one (by positivity : 0 < (2:ℝ)^B)] at w
  exact_mod_cast w

variable {J : Type} [Fintype J] [Nonempty J]

theorem signed_size (P : One.Input J) (t : Bool) {x : J → ℝ} (hx : InCube x) :
    let B := (plan P).bits
    B ≤ 4+(plan P).K+(plan P).K+(plan P).Λ ∧
    ∀ j, Dyadic B (Signed.reply P (.grid t) x j) ∧
      (t = true → Dyadic B (Signed.sent P (.grid t) x j)) := by
  intro B
  have h : InCube (Signed.sent P (.grid t) x) := by
    cases t
    · exact hx
    · exact snap_cube hx _
  refine ⟨(plan P).bits_bound,fun j => ⟨binary_size B (P.cube _ h j),?_⟩⟩
  intro e
  subst t
  exact binary_size B (hx j)

theorem finite_size (A : Problem J) (t : Bool) {x : J → ℝ} (hx : InCube x) :
    let P := Review.gameData A (.grid t)
    P.bits+1 ≤ (Finite.capacity P).H ∧
    ∀ j, Dyadic P.bits (P.O x j) ∧
      (t = true → Dyadic P.bits (Finite.send P t x j)) := by
  intro P
  have h : InCube (Finite.send P t x) := by
    cases t
    · exact hx
    · exact snap_cube hx _
  refine ⟨(Finite.fits P).bits,fun j => ⟨binary_size _ (A.self _ h j),?_⟩⟩
  intro e
  subst t
  exact binary_size _ (hx j)

/-- Even dimension one and fixed accuracy permit arbitrarily long exact
rational replies. The obstruction concerns a uniform price for *all*
intermediate scalars including exact oracle data, not approximate output. -/
theorem unbounded_exact (B : ℕ) :
    ∃ P : One.Input (Fin 1), P.ε = 1/2 ∧ ∀ x j, P.F x j ∈ Q ∧
      ∀ i m : ℕ, 0 < m → P.F x j = (i:ℝ)/m → 2^B < m := by
  let d : ℕ := 2^B+1
  have h : 1 ≤ (d:ℝ) := by exact_mod_cast (show 1 ≤ d from Nat.succ_pos _)
  let P : One.Input (Fin 1) :=
    { F := fun _ _ => 1/(d:ℝ)
      ε := 1/2
      pos := by norm_num
      small := by norm_num
      cube := fun _ _ _ => ⟨one_div_nonneg.mpr (by linarith),one_div_le_one_div_of_le
        zero_lt_one h |>.trans (by norm_num)⟩
      lip := fun x y _ _ => by
        simp only [One.dist₁,sub_self,abs_zero,sum_const_zero]
        exact sum_nonneg fun _ _ => abs_nonneg _ }
  refine ⟨P,rfl,fun x j => ⟨?_,?_⟩⟩
  · change 1/(d:ℝ) ∈ Q
    rational_data
  intro i m hm e
  change 1/(d:ℝ) = (i:ℝ)/m at e
  rw [div_eq_div_iff (by linarith : (d:ℝ) ≠ 0) (by positivity : (m:ℝ) ≠ 0),one_mul] at e
  have eq : m = i*d := by exact_mod_cast e
  have hi : 0 < i := by
    by_contra! z
    rw [show i=0 by omega,zero_mul] at eq
    omega
  exact (show 2^B < d from Nat.lt_succ_self _).trans_le
    ((Nat.le_mul_of_pos_left _ hi).trans_eq eq.symm)

end FixedPoint.Tariff
