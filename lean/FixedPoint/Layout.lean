import FixedPoint.Standard

/-! Replace the budget fields of a round by geometric and cardinality
conditions on the two subdivisions, using the draft's parameter choices. -/
noncomputable section
open Finset Real
namespace FixedPoint

theorem fine_dimension {J : Type} [Fintype J] (S : ℕ) :
    Fintype.card (FineKeys J S) = Fintype.card J * (2*S+1) := by
  rw [Fintype.card_prod,Features.count]

theorem coarse_dimension {J C : Type} [Fintype J] [Fintype C] (S : ℕ) :
    Fintype.card (CoarseKeys J C S) = 2 * Fintype.card J *
      (Fintype.card J * Fintype.card C * (2*S+1)) := by
  simp only [CoarseKeys,Features.Columns,Hyp,Fintype.card_prod,Fintype.card_bool,Features.count]
  ring

variable {J A E : Type} [Fintype J] [Nonempty J] [DecidableEq J] [Fintype A] [Fintype E]
  {P : Problem J} {a : Atoms J A} {w : J → Law A}
namespace Grid
variable (g : Grid P a w E)
def H := Params.depth g.B (P.p-1) P.ζ
def L := 256*(Fintype.card J:ℝ)^3*g.H*g.B*g.S
def factor := Params.factor g.L (P.p-1)
def N := g.L*g.K

omit [Fintype E] [DecidableEq J] in
theorem H_one : 1 ≤ (g.H:ℝ) := by
  have hB : 2 ≤ g.B := by linarith [g.hB,P.hp]
  have hh := Real.logb_le_logb_of_le (by norm_num : (1:ℝ) < 2) (by norm_num) hB
  rw [Real.logb_self_eq_one (by norm_num : (1:ℝ) < 2)] at hh
  have hz := Real.logb_nonneg (by norm_num : (1:ℝ) < 2)
    (one_le_div P.zeta_pos |>.mpr P.zeta_lt_one.le)
  exact (le_add_of_le_of_nonneg hh (div_nonneg hz (sub_nonneg.mpr P.hp.le))).trans (Nat.le_ceil _)

omit [Fintype E] [DecidableEq J] in
theorem S_one : 1 ≤ (g.S:ℝ) := by
  have hl := Real.logb_pos (by norm_num : (1:ℝ) < 2)
    ((one_lt_div P.zeta_pos).mpr P.zeta_lt_one)
  have hh : 0 < (g.S:ℝ) := hl.trans_le (Nat.le_ceil _)
  have hs : 0 < g.S := by exact_mod_cast hh
  exact_mod_cast hs

omit [Fintype E] [DecidableEq J] in
theorem L_pos : 0 < g.L := by
  have hd : 0 < (Fintype.card J:ℝ) := by exact_mod_cast Fintype.card_pos
  have hh : 0 < (g.H:ℝ) := lt_of_lt_of_le zero_lt_one g.H_one
  have hs : 0 < (g.S:ℝ) := lt_of_lt_of_le zero_lt_one g.S_one
  have hB := g.B_pos
  unfold L
  positivity

omit [Fintype E] [DecidableEq J] in
theorem budgets {C : Type} [Fintype C] (hK : g.K = g.B*g.factor)
    (size : (Fintype.card C:ℝ) ≤ 5*g.H*g.B*g.K)
    (hT : g.T ≤ 8*Fintype.card J*g.H*g.B*g.N) :
    (Fintype.card J:ℝ) * ((Fintype.card (CoarseKeys J C g.S) + 1:ℝ) * (1/g.N)) ≤ 1/8 ∧
    g.β / g.K ≤ g.margin / 8 := by
  have hd : 1 ≤ (Fintype.card J:ℝ) := by exact_mod_cast Fintype.card_pos
  have hb : 1 ≤ g.B := by linarith [g.hB,P.hp]
  have hk := hb.trans g.hK
  have hf : 0 < (g.factor:ℝ) := pos_of_mul_pos_right (hK ▸ g.K_pos) g.B_pos.le
  constructor
  · rw [coarse_dimension]
    push_cast
    rw [← mul_div_assoc,← mul_div_assoc,mul_one]
    apply Params.fine_budget hd g.H_one hb g.S_one hk (show g.L = _ from rfl)
      (show g.N = _ from rfl)
    have le : 2*(g.S:ℝ)+1 ≤ 3*g.S := by linarith [g.S_one]
    have h := mul_le_mul size le (by positivity) ((Nat.cast_nonneg _).trans size)
    linarith [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) (Fintype.card J))]
  · exact Params.error_budget hd g.H_one hb g.S_one g.hT hf (show g.L = _ from rfl)
      hK (show g.N = _ from rfl) hT (Params.factor_ok g.L_pos (sub_pos.mpr P.hp))

end Grid

/-- Primitive data of one axis subdivision. Counts allow unused padding tags.
No budget inequality, EAH transcript, reward, or LP solution is a field. -/
structure Layout (P : Problem J) (b : State J) where
  t : State J
  split : Subdivision b t
  a : Atoms J (Fin t.N)
  rep : ∀ j i, t.lo j i ≤ a.u j i ∧ a.u j i ≤ t.hi j i
  ne : ℕ
  nc : ℕ
  g : Grid P a t.w (Fin ne)
  labels : Labels g (Fin nc)
  ax : Axes g
  cell : ∀ k : J → ℕ, (∀ j, k j < ax.n j) → Region g
  box : ∀ k hk, (cell k hk).I = ax.box k
  active : (Fintype.card g.Active:ℝ) ≤ g.T
  hK : g.K = g.B*g.factor
  size : (nc:ℝ) ≤ 5*g.H*g.B*g.K
  hT : g.T ≤ 8*Fintype.card J*g.H*g.B*g.N
  light : ∀ k hk j, (t.w j).avg (fun u => flag (((cell k hk).fine j).W g.B (a.u j u))) ≤ 1/g.N

def Layout.prepare {b : State J} (d : Layout P b) : Prepared P b := by
  have h := d.g.budgets (C := Fin d.nc) d.hK (by simpa using d.size) d.hT
  have hp := mul_pos d.g.L_pos d.g.K_pos
  exact ⟨d.t,d.split,d.a,d.rep,d.ne,d.nc,d.g,⟨d.labels,d.ax,d.cell,d.box,d.active,1/d.g.N,
    div_nonneg zero_le_one hp.le,d.light,h.1,h.2⟩⟩

/-- Final reduction, with only the geometric cut, LP and partition interfaces. -/
theorem main (P : Problem J) (geometry : EAH.Geometry P.ζ) (solver : EAH.ExactLP)
    (partition : ∀ b : State J, Nonempty (Layout P b)) :
    ∃ t ≤ P.budget, ∃ x, Path P P.start t x ∧ InCube x ∧ dp P.p (P.F₀ x) x ≤ P.ε :=
  standard_run P geometry solver fun b => (partition b).map (fun d => d.prepare)

end FixedPoint
