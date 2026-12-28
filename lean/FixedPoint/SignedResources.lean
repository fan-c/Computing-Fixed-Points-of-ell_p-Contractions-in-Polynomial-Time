import FixedPoint.Setup

/-! A dense-array loop schedule. Matrix construction includes the objective,
the right hand side and support masks. A digit step and a pass through one
stored band have no data-dependent inner loops. -/
noncomputable section
open Real Finset
namespace FixedPoint
namespace Cost

theorem digits_bound {a : Base} {b k : ℕ} (h : a.Fits k b) :
    a.Fits (1+(max k 0+1)) (digits b) := by
  unfold digits
  push_cast
  exact (a.small (a := 8) (by norm_num) (by norm_num)).times (h.plus a.unit)

theorem rank_bound {a : Base} {t k : ℕ} (h : a.Fits k t) :
    a.Fits (1+(max k 0+1)) (rank t) := by
  unfold rank
  push_cast
  exact (a.small (a := 32) (by norm_num) (by norm_num)).times (h.plus a.unit)

theorem matrix_bound {a : Base} {m n i j : ℕ} (h : a.Fits i m) (g : a.Fits j n) :
    a.Fits (1+(max i 0+1)+(max j 0+1)) (matrix m n) := by
  unfold matrix
  push_cast
  exact ((a.small (a := 16) (by norm_num) (by norm_num)).times (h.plus a.unit)).times (g.plus a.unit)

theorem point_bound {a : Base} {d t b : ℕ}
    (hd : a.Fits 1 d) (ht : a.Fits 12 t) (hb : a.Fits 44 b) :
    a.Fits 51 (point d t b) := by
  have h := a.small (a := 32) (by norm_num) (by norm_num)
  have e := (a.small (a := 2) (by norm_num) (by norm_num)).times (digits_bound hb)
  unfold point
  push_cast
  exact h.plus (hd.times (((rank_bound ht).plus e).plus h))

end Cost

namespace One
open Cost
variable {J : Type} [Fintype J] [Nonempty J] [DecidableEq J]

namespace Input
variable (P : Input J)

def columns (_ : Input J) := poolLimit (Fintype.card J)
def rows := Simplex.rows P.columns (Fintype.card J)

omit [Nonempty J] [DecidableEq J] in
theorem column_size : P.base.Fits 4 P.columns := by
  unfold columns poolLimit
  push_cast
  exact ((P.base.small (a := 2) (by norm_num) (by norm_num)).times P.dimension).times
    (P.dimension.plus P.base.unit)

omit [Nonempty J] [DecidableEq J] in
theorem rows_size : P.base.Fits 7 P.rows := by
  have h := P.base.small (a := 2) (by norm_num) (by norm_num)
  unfold rows Simplex.rows
  push_cast
  exact ((h.times P.column_size).plus P.dimension).plus h

omit [DecidableEq J] in
theorem levels_size : P.base.Fits 8 P.levels := by
  have hd : 1 ≤ (Fintype.card J:ℝ) := by exact_mod_cast Fintype.card_pos
  have h := (P.delta_size.logInv (P.dimension.ln hd) P.delta.1 (by linarith)).degree
  rw [show P.δ/(Fintype.card J:ℝ) = P.γ*P.τ₀/(32*Fintype.card J) by unfold δ;ring] at h
  exact h

omit [DecidableEq J] in
theorem depth_size : P.base.Fits 44 P.depth := by
  unfold depth
  rw [Nat.cast_add]
  exact P.precisions.1.plus P.precisions.2

/- The two charged LP formats, with all coordinates of a signed pool as
columns even when a positive support is smaller. -/
omit [Nonempty J] [DecidableEq J] in
theorem formats {m : ℕ} (hm : m ≤ Fintype.card J+1) :
    let u := Fintype.card (Sign J)
    u ≤ P.columns ∧ u*m ≤ P.columns ∧
      Simplex.rows u (Fintype.card J) ≤ P.rows ∧
      Simplex.rows (u*m) (Fintype.card J) ≤ P.rows := by
  intro u
  have e : u = 2*Fintype.card J := by
    simp [u,mul_comm]
  have a : u*m ≤ P.columns := by rw [e]; exact Nat.mul_le_mul_left _ hm
  have b : u ≤ P.columns := by
    rw [e,columns,poolLimit]
    exact Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  unfold rows Simplex.rows
  omega

omit [DecidableEq J] in
theorem setup_size : P.base.Fits 57 P.setup := by
  have n : P.base.Fits 52 P.innerLimit := (P.inner _).1
  have r := (((P.levels_size.plus P.shift_size).plus P.depth_size).plus n).plus P.rounds
  have t := r.plus (P.base.small (a := 6) (by norm_num) (by norm_num))
  unfold setup
  push_cast
  exact (P.base.small (a := 512) (by norm_num) (by norm_num)).plus
    ((P.base.small (a := 4) (by norm_num) (by norm_num)).times t)

/-- A rectangular schedule with counters q and l from the actual walk.
The t outer passes may have stopped their inner loops early. -/
def arithmetic (t q l : ℕ) :=
  let d := Fintype.card J
  P.setup + q * point d t P.depth + l * matrix P.columns P.rows +
  t * (P.innerLimit * signed d P.columns + Cost.finish d t P.levels)

omit [DecidableEq J] in
theorem arithmetic_size {t q l : ℕ} (ht : t ≤ limit (Fintype.card J) P.mesh)
    (hq : (q:ℝ) ≤ P.base.x^69) (hl : (l:ℝ) ≤ P.base.x^70) :
    P.base.Fits 123 (P.arithmetic t q l) := by
  have tk := P.rounds.weaken (Nat.cast_nonneg t) (Nat.cast_le.mpr ht)
  have qk : P.base.Fits 69 q := ⟨by positivity,hq⟩
  have lk : P.base.Fits 70 l := ⟨by positivity,hl⟩
  have n : P.base.Fits 52 P.innerLimit := (P.inner _).1
  have c := P.base.small (a := 64) (by norm_num) (by norm_num)
  have a := P.base.small (a := 32) (by norm_num) (by norm_num)
  have d := P.dimension
  have m := P.column_size
  have f : P.base.Fits 20 (Cost.finish (Fintype.card J) t P.levels) := by
    have r := (P.base.small (a := 4) (by norm_num) (by norm_num)).times (rank_bound tk)
    have z := (P.base.small (a := 2) (by norm_num) (by norm_num)).times (digits_bound P.levels_size)
    unfold Cost.finish
    push_cast
    exact c.plus (d.times ((((a.times (d.plus P.base.unit)).plus r).plus z).plus a))
  have s : P.base.Fits 11 (signed (Fintype.card J) P.columns) := by
    unfold signed
    push_cast
    exact (c.plus ((c.times d).times m)).plus (((a.times d).times m).times m)
  have start := P.setup_size
  unfold arithmetic
  push_cast
  exact ((start.plus (qk.times (point_bound d tk P.depth_size))).plus
    (lk.times (matrix_bound m P.rows_size))).plus (tk.times ((n.times s).plus f))

end Input

namespace Machine
variable {P : Input J} (L : Simplex.Solver) (a : Evaluator P)

/-- Operation slots for the real-arithmetic schedule and the map residual.
The evaluator can also have the coordinate errors specified by Evaluator. -/
theorem endpoint_resources :
    let r := solve L a
    let X := 65536 + Fintype.card J + log (1/P.ε)
    Dyadic r.x ∧ InCube r.x ∧ dp 1 (P.F r.x) r.x ≤ P.ε ∧
    (r.queries:ℝ) ≤ X^69 ∧ (r.programs:ℝ) ≤ X^70 ∧
    (P.columns:ℝ) ≤ X^4 ∧ (P.rows:ℝ) ≤ X^7 ∧
    (P.arithmetic r.n r.queries r.programs:ℝ) ≤ X^123 := by
  obtain ⟨_,ht,dy,hx,hr,hq,hp⟩ := solve_spec L a
  exact ⟨dy,hx,by rw [dp_one];exact hr,hq,hp,P.column_size.upper,P.rows_size.upper,
    (P.arithmetic_size ht hq hp).upper⟩

/-- The accumulated charge of the concrete signed loop plus the cost of
the six startup scans and a dense array allocation per LP. -/
theorem endpoint_charges :
    let r := solve L a
    let X := 65536 + Fintype.card J + log (1/P.ε)
    let total := 512 + P.scans + r.ops + r.programs * Cost.matrix P.columns P.rows
    Dyadic r.x ∧ InCube r.x ∧ dp 1 (P.F r.x) r.x ≤ P.ε ∧
    (r.queries:ℝ) ≤ X^69 ∧ (r.programs:ℝ) ≤ X^70 ∧
    total ≤ P.arithmetic r.n r.queries r.programs ∧ (total:ℝ) ≤ X^123 := by
  intro r X total
  obtain ⟨dy,hx,hr,hq,hp,_,_,ha⟩ := endpoint_resources L a
  have hu := r.ops_bound r.n (by omega)
  have h : total ≤ P.arithmetic r.n r.queries r.programs := by
    have t := P.scans_le
    unfold total Input.arithmetic
    unfold Input.loopCost at hu
    unfold Input.columns at *
    dsimp only at *
    omega
  exact ⟨dy,hx,hr,hq,hp,h,(Nat.cast_le.mpr h).trans ha⟩

end Machine
end One
end FixedPoint
