import Legacy.Operational

/-! Slot substitution, including calls nested inside a projected
response. The constructors specify the scalar expressions, without an
assumption on their cost. Proofs use the concrete kernel bounds. -/
noncomputable section
open Finset
namespace FixedPoint
open EAH Ellipsoid Arrays Arrays.Assembly Tables Bang.ScanCost

inductive AssemblyOps : ℕ → ℕ → ℕ → Prop where
  | pair {I A : Type} [Fintype I] [Fintype A] {B : Box I} {U : EAH.Rows I A} (z : Pair B U) :
      AssemblyOps (pairVariables (Fintype.card I) (Fintype.card A))
        (pairConstraints (Fintype.card I) (Fintype.card A))
        ((assemble (pairs B U) 0).ops + (thinning z).ops)
  | balance {I A : Type} [Fintype I] [Fintype A] (D : Simplex.Data A I) (c : A → ℝ) :
      AssemblyOps (Fintype.card A) (Simplex.rows (Fintype.card A) (Fintype.card I))
        (assemble (laws D univ) c).ops
  | thin {I A : Type} [Fintype I] [Fintype A] (D : Simplex.Data A I) (μ : Law A) (i : A) :
      AssemblyOps (Fintype.card A) (Simplex.rows (Fintype.card A) (Fintype.card I))
        (Simplex.prep μ i + (assemble (laws D μ.supp) (Simplex.indicator i)).ops)

theorem AssemblyOps.bound {c r n : ℕ} (h : AssemblyOps c r n) : n ≤ Cost.matrix c r := by
  cases h with
  | pair z => exact pair_total z
  | balance D c => exact (law_assembly D _ c).2
  | thin D μ i => exact Simplex.reduce_arrays D μ i

/-- A literal allocation may be kept, or replaced by the individual
instructions for the data at the invocation. Unused instructions are
allowed padding. -/
inductive Replay : Bill → ℕ → Prop where
  | padded (a : Bill) : Replay a a.ops
  | seq {a b : Bill} {n m : ℕ} (left : Replay a n) (right : Replay b m) :
      Replay (a.seq b) (n+m)
  | matrix {n c r : ℕ} (f : Fin n → ℕ) (h : ∀ i : Fin n, AssemblyOps c r (f i)) :
      Replay (.lp n c r) (∑ i, f i)
  | time (d g h t β : ℝ) :
      Replay (.work .signs 32) ((Initialize.Endpoint.time d g h t).ops +
        (Initialize.Endpoint.temperature β h).ops + 1)
  | pool {J : Type} [Fintype J] [Nonempty J] {P : One.Input J}
      {p : J → Law (Fin P.mesh)} {t q : ℕ} (s : One.Bands.Memory P p t)
      (a : One.Evaluator P) (z : Fin q → J → ℝ) :
      Replay (.work .grid (q*Cost.point (Fintype.card J) t P.depth))
        (∑ i, (One.Counting.response s a P.precision (z i)).ops)
  | finish {J : Type} [Fintype J] (c : One.Cloud J) (ν : Law c.A) (α : ℝ)
      (est : ν.Support → ℝ) (small : Fintype.card c.A ≤ Fintype.card J+1) :
      Replay (.work .trim (One.Machine.post (Fintype.card J)))
        ((One.Machine.trimWeights c.μ α).ops + (Scalar.positive ν).ops +
          (One.Machine.clippedTable c ν).ops + (One.Machine.extremes (One.trimmed c ν)).ops +
          (One.Machine.selection ν.onSupport (fun i => Scalar.reg (est i))).ops + 16)
  | wall {J I : Type} [Fintype J] [Fintype I] [DecidableEq I] [Nonempty I]
      (P : Problem J) (h : Fintype.card I ≤ max P.nf P.outerDim)
      (B : Box I) (ν : ℝ) (e : Shape I) (v : I → ℝ) :
      Replay (.work .screen P.cutWork) ((Scalar.screen B ν e.c v).ops + (Dense.cut e v).ops)
  | fine {J : Type} [Fintype J] [Nonempty J] [DecidableEq J] {P : Problem J}
      {b : State J} (s : Stage P b) (k : J → ℕ) (hk : ∀ j, k j < s.r.frame.ax.n j) (q : FineGuess J)
    (e : Shape (FineKeys J s.r.grid.S)) (v : FineKeys J s.r.grid.S → ℝ) (x y r : J → ℝ)
    (box : Box (FineKeys J s.r.grid.S)) (ν : ℝ) :
      Replay (.work .fine P.fineWork) (let d := s.r.frame.cell k hk
    (Scalar.point d s.r.steps q).ops +
      ((Dense.cut e v).ops + (Scalar.evaluate P.γ P.p x y).ops +
      (Scalar.fineRow d.I s.r.grid.v d.fine s.r.grid.S x r).ops +
      (Scalar.screen box ν e.c v).ops + 2))
  | coarse {J : Type} [Fintype J] [Nonempty J] [DecidableEq J] {P : Problem J}
      {b : State J} (s : Stage P b) [Nonempty (Fin s.r.nc)] (q : ∀ i, s.r.grid.Guess i) (c : J → Fin s.r.ne → ℝ)
    (i : Hyp J) (ξ : s.r.grid.Active → Hyp J → ℝ) (χ : Fin P.spins → s.r.grid.Active → Bool)
    (last : s.r.grid.Active → Bool) (θ : Law (Hyp J))
    (k : J → ℕ) (hk : ∀ j, k j < s.r.frame.ax.n j)
    (μ : Law (Fin s.K.N)) (xs rs : Fin s.K.N → J → ℝ)
    (e : Shape (CoarseKeys J (Fin s.r.nc) s.r.grid.S))
    (v : CoarseKeys J (Fin s.r.nc) s.r.grid.S → ℝ) (ν : ℝ) :
      Replay (.work .coarse P.coarseWork) (let z := Scalar.endpoints s.r.grid q
    ((Scalar.screen s.r.frame.labels.box ν e.c v).ops + (Dense.cut e v).ops) +
      (Scalar.certificate (s.r.frame.cell k hk).I s.r.grid.v μ xs rs).ops +
      z.ops + (Scalar.payoffs s.r.grid c z.val).ops +
      (Scalar.slopes s.r.frame.labels.tag c (Frame.normal s.r.grid) i s.r.grid.S).ops +
      ((normalized s.r.grid.T ξ last).ops +
        (positions s.r.grid.v θ (fun a => s.r.grid.read (q a).val)).ops +
        Fintype.card (Hyp J)) +
      (∑ j, ((flags s.r.grid.T ξ (χ j)).ops + 2*P.axes)))
  | post {J : Type} [Fintype J] [Nonempty J] [DecidableEq J] {P : Problem J}
      {b : State J} {n : ℕ} (m : Store P b n) (s : Stage P b) {B : Type} [Fintype B]
      (R : Round s.r.grid (Fin s.K.N) B) (l : Hyp J) (h : n ≤ P.budget) (hb : Fintype.card B ≤ P.outerDim+1)
    {I : Type} [Fintype I] (μ : Law I) (lab : μ.Support → Hyp J)
    (hi : Fintype.card I ≤ P.Nc) (hs : Fintype.card μ.Support ≤ P.outerDim+1) :
      Replay (.work .median P.postWork) (m.medians.ops + (Scalar.positive μ).ops + (Scalar.condition μ.onSupport lab).ops +
      ((tiles m).ops + (tags m).ops + (representatives m).ops +
      (BoxData.coefficients s.r.frame.labels).ops + (BoxData.tileValues s.r.grid).ops +
      (nextMarks m s R l).ops + (allKeys m).ops + (scoreTests s R).ops +
      (Shared.active s.r.grid.α).ops))

theorem Replay.safe {a : Bill} {n : ℕ} (h : Replay a n) : n ≤ a.ops := by
  induction h with
  | padded => exact le_rfl
  | seq _ _ i j => exact Nat.add_le_add i j
  | matrix f h =>
    have t := sum_le_sum (s := univ) fun i _ => (h i).bound
    simpa only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul,Bill.ops] using t
  | time d g h t β => exact (Initialize.Endpoint.time_spec d g h t β).2.2
  | pool s a z =>
    have t := sum_le_sum (s := univ) fun i _ => One.Counting.point_slot s a (z i)
    simpa only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul,Bill.ops] using t
  | finish c ν α est small => exact One.Machine.signed_post c ν α est small
  | wall P h B ν e v => exact (P.screen_slot h B ν e v).2
  | fine s k hk q e v x y r box ν => exact fine_cost s k hk q e v x y r box ν
  | coarse s q c i ξ χ last θ k hk μ xs rs e v ν =>
    exact coarse_cost s q c i ξ χ last θ k hk μ xs rs e v ν
  | post m s R l h hb μ lab hi hs =>
    have u := full_post m s R l h hb μ lab hi hs
    have v := (Shared.active_eq s).2
    rw [Bill.ops]
    omega

namespace RealRun
variable {J : Type} [Fintype J] [Nonempty J] [DecidableEq J]

/-- Every local unpadding of the same run, including nested recoveries,
has the stated scalar bound with the same map count, LP count and caps. -/
theorem kernel_bound (O : Arrays.Backend) (I : Instance J) :
    let y := solve O I
    InCube y.x ∧ dp I.p (I.F y.x) y.x ≤ I.ε ∧ y.trace.fits y.columns y.rows ∧
    I.cost y.report ∧ ∀ n, Replay y.trace n → I.cost {y.report with scalarSlots := n} := by
  intro y
  obtain ⟨hx,hr,hf,hc⟩ := headline O I
  refine ⟨hx,hr,hf,hc,?_⟩
  intro n actual
  change I.cost y.report at hc
  dsimp only [Instance.cost,Output.report] at hc ⊢
  by_cases hp : I.p = 1 <;> simp only [hp,if_true,if_false] at hc ⊢ <;>
    rcases hc with ⟨a,b,c,d,e⟩ <;> exact ⟨a,b,c,d,(Nat.cast_le.mpr actual.safe).trans e⟩

end RealRun
end FixedPoint
