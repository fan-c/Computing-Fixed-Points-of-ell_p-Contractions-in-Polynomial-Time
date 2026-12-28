import FixedPoint.RationalMinty

noncomputable section
open Finset Real
namespace FixedPoint.RatGame

open One.Paper
variable {J : Type} [Fintype J] [Nonempty J] (A : Problem J)

theorem snap_distance {x : J → ℝ} (hx : InCube x) (k : ℕ) :
    dp A.p (snap k x) x ≤ Fintype.card J * (1/2:ℝ)^k :=
  dp_bound A.hp.le (by positivity) fun j => (Grid.spec k (hx j)).2.1.trans
    (half_le_self (by positivity))

/-- The logical point never moves. Only the device's copy can be snapped. -/
def rounded (gridInput : Bool) : Data J := by
  let k := (precise A).bits
  let copy (x : J → ℝ) := if gridInput then snap k x else x
  have h (x) (hx : InCube x) : InCube (copy x) := by
    unfold copy;split;exact snap_cube hx _;exact hx
  refine ⟨A,fun x => snap k (A.F₀ (copy x)),fun x hx => snap_cube (A.self _ (h x hx)) _,?_⟩
  intro x hx
  have e : dp A.p (copy x) x ≤ Fintype.card J * (1/2:ℝ)^k := by
    unfold copy;split
    · exact snap_distance A hx k
    · apply dp_bound A.hp.le (by positivity)
      intro j;rw [sub_self,abs_zero];positivity
  apply (dp_tri A.hp.le _ (A.F₀ (copy x)) _).trans
  apply le_trans _ (precise A).precision
  change _ ≤ 2*Fintype.card J*(1/2:ℝ)^k
  linarith [snap_distance A (A.self _ (h x hx)) k,(A.lip _ _ (h x hx) hx).trans e]

theorem grid_value (gridInput : Bool) {x} (hx : InCube x) (j : J) :
    ∃ n : ℕ, (rounded A gridInput).O x j = n/(2:ℝ)^(precise A).bits := by
  let k := (precise A).bits
  let y := if gridInput then snap k x else x
  have c : InCube y := by unfold y;split;exact snap_cube hx _;exact hx
  exact (Grid.spec k (A.self _ c j)).2.2

omit [Nonempty J] in
theorem exact_input (P : Data J) (hp : P.p ∈ Q) (he : P.ε ∈ Q) :
    P.γ ∈ Q ∧ P.μ ∈ Q ∧ P.z ∈ Q ∧ P.t ∈ Q ∧ ∀ x : ℝ, x ∈ Q → P.score x ∈ Q := by
  have hg : P.γ ∈ Q := by unfold Problem.γ;rational_data
  have hm : P.μ ∈ Q := by unfold Data.μ margin₀;rational_data
  refine ⟨hg,hm,?_,by unfold Data.t;rational_data,fun x hx => ?_⟩
  · change P.μ/(8*Fintype.card J) ∈ Q
    rational_data
  · exact Q.mul_mem hx (pw_rational (Q.sub_mem hp Q.one_mem) hx _)

end FixedPoint.RatGame
