import FixedPoint
import Machine
import Legacy
open FixedPoint
noncomputable section

namespace Check

def reflection (p : ℝ) (hp : 1 ≤ p) : Instance (Fin 1) where
  p := p
  hp := hp
  ε := 1/2
  positive := by norm_num
  small := by norm_num
  F x i := 1-x i
  cube x hx i := by
    obtain ⟨a,b⟩ := hx i
    exact ⟨by linarith, by linarith⟩
  lip x y _ _ := by
    unfold dp
    exact le_of_eq (congrArg (fun z : ℝ => z ^ (1/p : ℝ))
      (Finset.sum_congr rfl (fun i _ => by
        rw [show 1-x i-(1-y i) = y i-x i by ring,abs_sub_comm])))

theorem checkedReport (I : Instance (Fin 1)) (O : Arrays.Backend) :
    let r := (RealRun.solve O I).report
    InCube r.x ∧ dp I.p (I.F r.x) r.x ≤ I.ε ∧ I.cost r := by
  obtain ⟨a,b,_,c,_⟩ := RealRun.kernel_bound O I
  exact ⟨a,b,c⟩

theorem singleton_one (O : Arrays.Backend) :
    let r := (RealRun.solve O (reflection 1 le_rfl)).report
    r.x 0 ∈ Set.Icc (1/4:ℝ) (3/4) ∧ r.columns = 4 ∧ r.rows = 11 := by
  obtain ⟨_,hr,hc⟩ := checkedReport (reflection 1 le_rfl) O
  generalize (RealRun.solve O (reflection 1 le_rfl)).report = r at *
  change dp 1 (fun i => 1-r.x i) r.x ≤ 1/2 at hr
  rw [One.dp_one,One.dist₁,Fintype.sum_unique,show (default : Fin 1) = 0 by rfl,abs_le] at hr
  dsimp only [Instance.cost] at hc
  rw [if_pos (show (reflection 1 le_rfl).p = 1 from rfl)] at hc
  rw [Fintype.card_fin] at hc
  refine ⟨⟨by linarith [hr.2],by linarith [hr.1]⟩,?_,?_⟩ <;> omega

theorem singleton_fraction (O : Arrays.Backend) :
    let r := (RealRun.solve O (reflection (3/2) (by norm_num))).report
    InCube r.x ∧ dp (3/2) (fun i => 1-r.x i) r.x ≤ 1/2 ∧
      (r.queries:ℝ) ≤ (6:ℝ)^((18:ℝ)*(740:ℕ)/(1/2:ℝ)) := by
  obtain ⟨hc,hr,hk⟩ := checkedReport (reflection (3/2) (by norm_num)) O
  generalize (RealRun.solve O (reflection (3/2) (by norm_num))).report = r at *
  refine ⟨hc,hr,?_⟩
  unfold Instance.cost at hk
  have h : (3/2:ℝ) ≠ 1 := by norm_num
  simp only [reflection,if_neg h,Fintype.card_fin] at hk
  have lg : Real.logb 2 4 = 2 := by
    rw [Real.logb,show (4:ℝ) = 2*2 by norm_num,Real.log_mul (by norm_num) (by norm_num)]
    have b : 0 < Real.log 2 := Real.log_pos (by norm_num)
    field_simp
    ring
  have t : min (1:ℝ) (3/2-1) = 1/2 := by norm_num
  have z : ⌈Real.logb 2 (2*((1:ℕ):ℝ)/(1/2))⌉₊ = 2 := by
    rw [show 2*((1:ℕ):ℝ)/(1/2) = 4 by norm_num,lg]
    norm_num
  have u := hk.1
  rw [t,z,show ((1:ℕ):ℝ)*(3/2)*((2:ℕ):ℝ)/(1/2) = 6 by norm_num] at u
  exact u

theorem fixed_dims (O : Arrays.Backend) :
    let y := RealRun.solve O (reflection 1 le_rfl)
    y.trace.fits 4 11 := by
  have t := (RealRun.headline O (reflection 1 le_rfl)).2.2.1
  obtain ⟨_,c,r⟩ := singleton_one O
  dsimp only [RealRun.Output.report] at c r
  rwa [c,r] at t

#print axioms checkedReport
#print axioms fixed_dims
#print axioms singleton_one
#print axioms singleton_fraction

theorem review_one (O : Arrays.Backend) :
    let r := Review.fromLP .exact (reflection 1 le_rfl) O
    r.x 0 ∈ Set.Icc (1/4:ℝ) (3/4) ∧ r.x 0 ∈ One.Paper.Q ∧
      r.columns = 4 ∧ r.rows = 2 := by
  obtain ⟨_,h,c⟩ := Review.fromLP_spec .exact (reflection 1 le_rfl) O
  generalize Review.fromLP .exact (reflection 1 le_rfl) O = r at *
  change dp 1 (fun i => 1-r.x i) r.x ≤ 1/2 at h
  rw [One.dp_one,One.dist₁,Fintype.sum_unique,show (default : Fin 1) = 0 by rfl,abs_le] at h
  unfold Review.limits at c
  rw [dif_pos (show (reflection 1 le_rfl).p = 1 from rfl),Fintype.card_fin] at c
  exact ⟨⟨by linarith [h.2],by linarith [h.1]⟩,c.1 0,c.2.2.2⟩

theorem review_fraction (L : One.Paper.BasicLP) (E : RatGame.Engine) (o : E.rational) :
    let r := Review.run L E (.grid false) (reflection (3/2) (by norm_num))
    InCube r.x ∧ (∀ j, r.x j ∈ One.Paper.Q) ∧ dp (3/2) (fun i => 1-r.x i) r.x ≤ 1/2 := by
  obtain ⟨x,y,z,_⟩ := Review.rational_grid L E (reflection (3/2) (by norm_num))
    o (by change (3/2:ℝ) ∈ One.Paper.Q;rational_data)
    (by change (1/2:ℝ) ∈ One.Paper.Q;rational_data) false
  exact ⟨x,y,z⟩

#print axioms review_one
#print axioms review_fraction
theorem exact_solution (p : ℝ) (hp : 1 ≤ p) (h : p ∈ One.Paper.Q) :
    let I := reflection p hp
    let r := Review.solution .exact I
    InCube r.x ∧ (∀ j, r.x j ∈ One.Paper.Q) ∧ dp p (fun i => 1-r.x i) r.x ≤ 1/2 ∧
      Review.limits I r ∧ Review.ordinary RatGame.rational_solver.choose .exact I r := by
  apply Review.solution_costs .exact (reflection p hp) h
  · change (1/2:ℝ) ∈ One.Paper.Q
    rational_data
  · intro _ x _ hx j
    exact One.Paper.Q.sub_mem One.Paper.Q.one_mem (hx j)

theorem integer_accept (P : RatGame.Data (Fin 1)) (hp : P.p = 2) (x : Fin 1 → ℝ) :
    P.test x ↔ |P.residual x 0|^2 ≤ (P.ε/2)^2 := by
  unfold RatGame.Data.test RatGame.Data.score RatGame.Data.power RatGame.pw
  rw [Fintype.sum_unique, show (default : Fin 1) = 0 by rfl]
  norm_num [hp,sq]

theorem rounded_solution :
    let r := Review.solution (.grid false) (reflection (3/2) (by norm_num))
    InCube r.x ∧ (∀ j, r.x j ∈ One.Paper.Q) ∧ dp (3/2) (fun i => 1-r.x i) r.x ≤ 1/2 := by
  obtain ⟨x,y,z,_⟩ := Review.solution_grid (reflection (3/2) (by norm_num))
    (by change (3/2:ℝ) ∈ One.Paper.Q;rational_data)
    (by change (1/2:ℝ) ∈ One.Paper.Q;rational_data) false
  exact ⟨x,y,z⟩

#print axioms exact_solution
#print axioms integer_accept
#print axioms rounded_solution

theorem cost_reflection (p : ℝ) (hp : 1 ≤ p) (rat : p ∈ One.Paper.Q) (u : Review.Mode) :
    let I := reflection p hp
    let B := RatGame.rational_solver.choose
    let a := Review.solution u I
    Review.arithmetic (One.Paper.fromSolver B.oracle.simplex) (RatGame.bridge B.oracle) u I a ∧
      dp p (fun i => 1-a.x i) a.x ≤ 1/2 := by
  have m : Review.RationalMap u (reflection p hp) :=
    fun _ _ _ x j => One.Paper.Q.sub_mem One.Paper.Q.one_mem (x j)
  obtain ⟨_,_,e,_,_,a⟩ := Review.solution_arithmetic u (reflection p hp) rat
    (by change (1/2:ℝ) ∈ One.Paper.Q;rational_data) m
  exact ⟨a,e⟩

theorem cost_one :
    let I := reflection 1 le_rfl
    let B := RatGame.rational_solver.choose
    Review.arithmetic (One.Paper.fromSolver B.oracle.simplex) (RatGame.bridge B.oracle)
      .exact I (Review.solution .exact I) :=
  (cost_reflection 1 le_rfl One.Paper.Q.one_mem .exact).1

theorem cost_fraction (snap : Bool) :
    let I := reflection (3/2) (by norm_num)
    let B := RatGame.rational_solver.choose
    Review.arithmetic (One.Paper.fromSolver B.oracle.simplex) (RatGame.bridge B.oracle)
      (.grid snap) I (Review.solution (.grid snap) I) :=
  (cost_reflection (3/2) (by norm_num) (by rational_data) (.grid snap)).1

#print axioms cost_reflection
#print axioms cost_one
#print axioms cost_fraction

def measured (p : ℝ) (hp : 1 ≤ p) (rat : p ∈ One.Paper.Q) (u : Review.Mode) :=
  Review.evaluated u (reflection p hp) rat (by change (1/2:ℝ) ∈ One.Paper.Q;rational_data)
    (fun _ _ _ x j => One.Paper.Q.sub_mem One.Paper.Q.one_mem (x j))

theorem source_reflection (p : ℝ) (hp : 1 ≤ p) (rat : p ∈ One.Paper.Q) (u : Review.Mode) :
    let z := measured p hp rat u
    Review.metered (reflection p hp) z ∧ dp p (fun i => 1-z.point i) z.point ≤ 1/2 := by
  obtain ⟨_,_,_,r,b,_⟩ := Review.solution_source u (reflection p hp) rat
    (by change (1/2:ℝ) ∈ One.Paper.Q;rational_data)
    (fun _ _ _ x j => One.Paper.Q.sub_mem One.Paper.Q.one_mem (x j))
  exact ⟨b,r⟩

theorem source_one :
    let z := measured 1 le_rfl One.Paper.Q.one_mem .exact
    Review.metered (reflection 1 le_rfl) z ∧ dp 1 (fun i => 1-z.point i) z.point ≤ 1/2 :=
  source_reflection 1 le_rfl One.Paper.Q.one_mem .exact

theorem source_fraction (snap : Bool) :
    let z := measured (3/2) (by norm_num) (by rational_data) (.grid snap)
    Review.metered (reflection (3/2) (by norm_num)) z ∧
      dp (3/2) (fun i => 1-z.point i) z.point ≤ 1/2 :=
  source_reflection (3/2) (by norm_num) (by rational_data) (.grid snap)

#print axioms source_reflection
#print axioms source_one
#print axioms source_fraction
def half : Bits.Short 4 (1/2) := by
  have v := Bits.small (show 2 ≤ 2^2 by decide)
  have z := (Bits.one.div v).up (by decide : 0+2 ≤ 4)
  simpa using z

theorem signed_bits (L : One.Paper.BasicLP) (copy : Bool) (c : ℕ) :
    let P := (reflection 1 le_rfl).signed rfl
    let x := (Bits.EndOne.path P L copy).x
    x 0 ∈ Set.Icc (1/4:ℝ) (3/4) ∧
      Bits.runsWithin (Bits.EndOne.job P L 4 0 copy half) c := by
  let P := (reflection 1 le_rfl).signed rfl
  obtain ⟨_,g,_,_,_,_,_,h⟩ := Bits.EndOne.signedTime P L 4 0 copy half c
  refine ⟨?_,h⟩
  let z := Bits.EndOne.path P L copy
  change One.dist₁ (fun i => 1-z.x i) z.x ≤ 1/2 at g
  rw [One.dist₁,Fintype.sum_unique,show (default : Fin 1) = 0 from rfl,abs_le] at g
  change (1:ℝ)/4 ≤ z.x 0 ∧ z.x 0 ≤ 3/4
  constructor <;> linarith

def frac := (reflection (3/2) (by norm_num)).finite (by norm_num [reflection])

theorem finite_bits (O : RatGame.Engine) (copy : Bool) (r c : ℕ)
    (h : Bits.Distribution (Bits.EndFinite.band frac 4 r copy) O) :
    let x := (Bits.EndFinite.path frac O copy).val.val
    dp (3/2) (fun i => 1-x i) x ≤ 1/2 ∧
    (∀ j, x j ∈ One.Paper.Q) := by
  have p : Bits.Short 4 frac.p := by
    have z := (Bits.small (show 3 ≤ 2^2 by decide)).div (Bits.small (show 2 ≤ 2^2 by decide))
    simpa [frac,Instance.finite,reflection] using z
  obtain ⟨_,g,_,_,_,_,_,_,_,a,_⟩ := Bits.EndFinite.finiteTime frac O 4 r copy p half h c
  refine ⟨g,fun j => ?_⟩
  obtain ⟨q,e,_⟩ := a.1 j
  rw [← e]
  exact (Bits.Short.ofCode (q:=q) le_rfl).rat

#print axioms signed_bits
#print axioms finite_bits
theorem signed_replay (L : One.Paper.BasicLP) (copy : Bool) (c : ℕ) :
    let P := (reflection 1 le_rfl).signed rfl
    (TM.EndOne.signedImage P L 4 0 copy half).Executes c := by
  let P := (reflection 1 le_rfl).signed rfl
  obtain ⟨_,_,_,_,_,_,_,_,t⟩ := TM.EndOne.signedReplay P L 4 0 copy half c
  exact t

theorem finite_replay (O : RatGame.Engine) (copy : Bool) (r c : ℕ)
    (h : Bits.Distribution (Bits.EndFinite.band frac 4 r copy) O) :
    ∃ hp : Bits.Short 4 frac.p, (TM.EndFinite.finiteImage frac O 4 r copy hp half h).Executes c := by
  have p : Bits.Short 4 frac.p := by
    have z := (Bits.small (show 3 ≤ 2^2 by decide)).div (Bits.small (show 2 ≤ 2^2 by decide))
    simpa [frac,Instance.finite,reflection] using z
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,t⟩ := TM.EndFinite.finiteReplay frac O 4 r copy p half h c
  exact ⟨p,t⟩

#print axioms signed_replay
#print axioms finite_replay
end Check
