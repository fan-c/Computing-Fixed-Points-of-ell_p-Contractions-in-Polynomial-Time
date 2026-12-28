import FixedPoint.FiniteCharges

/-! Public finite-p solver. The LP backend fixes the choice among equal
optima. All comparisons, powers and elementary functions use exact reals. -/
noncomputable section
namespace FixedPoint

structure Instance (J : Type) [Fintype J] where
  p : ℝ
  hp : 1 ≤ p
  ε : ℝ
  positive : 0 < ε
  small : ε ≤ 1
  F : (J → ℝ) → J → ℝ
  cube : ∀ x, InCube x → InCube (F x)
  lip : ∀ x y, InCube x → InCube y → dp p (F x) (F y) ≤ dp p x y

structure Report (J : Type) where
  x : J → ℝ
  queries : ℕ
  programs : ℕ
  columns : ℕ
  rows : ℕ
  scalarSlots : ℕ

namespace Instance
variable {J : Type} [Fintype J] [Nonempty J] [DecidableEq J]
  (I : Instance J) (O : EAH.Oracle)

def signed (h : I.p = 1) : One.Input J where
  F := I.F
  ε := I.ε
  pos := I.positive
  small := I.small
  cube := I.cube
  lip x y a b := by simpa only [h,One.dp_one] using I.lip x y a b

def finite (h : I.p ≠ 1) : Problem J :=
  ⟨I.p,lt_of_le_of_ne I.hp (Ne.symm h),I.ε,I.positive,I.small,I.F,I.cube,I.lip⟩

def run : Report J :=
  if h : I.p = 1 then
    let P := I.signed h
    let r := One.Machine.solve O.simplex P.exactEvaluator
    ⟨r.x,r.queries,r.programs,P.columns,P.rows,512 + P.scans + r.ops + r.programs * Cost.matrix P.columns P.rows⟩
  else
    let P := I.finite h
    let r := finiteRun O P
    ⟨r.x,r.queries,r.programs,P.cols,P.rows,r.charge⟩

def cost (r : Report J) : Prop :=
  let d := Fintype.card J
  if I.p = 1 then
    let X := 65536 + (d:ℝ) + Real.log (1/I.ε)
    (r.queries:ℝ) ≤ X^69 ∧ (r.programs:ℝ) ≤ X^70 ∧
    r.columns = 2*d*(d+1) ∧ r.rows = 2*r.columns+d+2 ∧
    (r.scalarSlots:ℝ) ≤ X^123
  else
    let Λ := ⌈Real.logb 2 (2*(d:ℝ)/I.ε)⌉₊
    let τ := min 1 (I.p-1)
    let B := (d:ℝ)*I.p*Λ/τ
    (r.queries:ℝ) ≤ B^((18:ℝ)*(740:ℕ)/τ) ∧
    (r.programs:ℝ) ≤ B^((18:ℝ)*(742:ℕ)/τ) ∧
    (r.columns:ℝ) ≤ B^((18:ℝ)*(368:ℕ)/τ) ∧
    (r.rows:ℝ) ≤ B^((18:ℝ)*(369:ℕ)/τ) ∧
    (r.scalarSlots:ℝ) ≤ B^((18:ℝ)*(2233:ℕ)/τ)

/-- A single output function on all finite real p ≥ 1. The resource
claim is about actual oracle counters and the stated scalar schedule. -/
theorem run_spec :
    let r := I.run O
    InCube r.x ∧ dp I.p (I.F r.x) r.x ≤ I.ε ∧ I.cost r := by
  dsimp only [run,cost]
  by_cases h : I.p = 1
  · rw [dif_pos h,if_pos h]
    obtain ⟨_,hx,hr,hq,hp,_,ha⟩ :=
      One.Machine.endpoint_charges O.simplex (I.signed h).exactEvaluator
    refine ⟨hx,?_,hq,hp,rfl,rfl,ha⟩
    conv => lhs;arg 1;rw [h]
    exact hr
  · rw [dif_neg h,if_neg h]
    obtain ⟨hx,hr,hq,hp,hm,hn,_,ha⟩ := finite_charges O (I.finite h)
    exact ⟨hx,hr,hq,hp,hm,hn,ha⟩

end Instance
end FixedPoint
