import FixedPoint.Scalar

/-! The only input from F is the response vector y. The row and trial
certificate are functions of the retained positions and residual vectors. -/
noncomputable section
open Finset
namespace FixedPoint
namespace Scalar
open Features

def absPower (p t : ℝ) : Scalar ℝ := ⟨|t|^p,2⟩

variable {J : Type} [Fintype J]

def evaluate (γ p : ℝ) (x y : J → ℝ) :=
  (table fun j => ((((reg 1).sub (reg γ)).mul (reg (y j))).sub (reg (x j)))).bind
    fun r =>
      let s := Scalar.sum univ fun j => absPower p (r j)
      (⟨s.val ^ (1 / p : ℝ),s.ops+2⟩ : Scalar ℝ).bind fun v => reg (r,v)

theorem evaluate_eq (P : Problem J) (x : J → ℝ) :
    (evaluate P.γ P.p x (P.F₀ x)).val = (P.G x, dp P.p (P.F x) x) := rfl

theorem evaluate_ops (γ p : ℝ) (x y : J → ℝ) :
    (evaluate γ p x y).ops = 6*Fintype.card J + 2 := by
  simp only [evaluate,Scalar.bind,table,reg,mul,sub,Scalar.sum,absPower,
    sum_const,card_univ,smul_eq_mul]
  ring

def outwardL (a x t : ℝ) : Scalar ℝ :=
  if x = a then ⟨min t 0,2⟩ else ⟨0,1⟩

def outwardR (b x t : ℝ) : Scalar ℝ :=
  if x = b then ⟨max t 0,2⟩ else ⟨0,1⟩

theorem outwardL_eq (a x t : ℝ) : (outwardL a x t).val = leftPart a x t := by
  unfold outwardL leftPart
  split <;> rfl
theorem outwardR_eq (b x t : ℝ) : (outwardR b x t).val = rightPart b x t := by
  unfold outwardR rightPart
  split <;> rfl

def feature (z : ℝ) {S : ℕ} : Key S → Scalar ℝ
  | none => reg 1
  | some (k,true) => (reg 1).add (power z (k.val+1))
  | some (k,false) => (reg 1).sub (power z (k.val+1))

theorem feature_eq (z : ℝ) {S : ℕ} (i : Key S) : (feature z i).val = ψ z i := by
  rcases i with _|⟨k,b⟩
  · rfl
  cases b <;> simp [feature,ψ,reg,add,sub,power_eq]

theorem feature_ops (z : ℝ) {S : ℕ} (i : Key S) : (feature z i).ops ≤ S+1 := by
  rcases i with _|⟨k,b⟩
  · exact Nat.zero_le _
  cases b <;> simp only [feature,add,sub,power_eq,reg] <;> omega

variable {E : Type} (I : Cell J E) (v : J → E → ℝ) (f : J → Tile) (S : ℕ)
    (x y : J → ℝ)

def fineRow := table fun i : FineKeys J S =>
  let j := i.1
  let u := outwardL (v j (I.lo j)) (x j) (y j)
  let w := outwardR (v j (I.hi j)) (x j) (y j)
  let z := ((reg (x j)).sub (reg (f j).c)).div (reg (f j).h)
  ((reg (y j)).sub (u.add w)).mul (z.bind fun t => feature t i.2)

theorem fineRow_eq (i : FineKeys J S) :
    (fineRow I v f S x y).val i = I.par v x y i.1 * ψ ((f i.1).z (x i.1)) i.2 := by
  simp only [fineRow,table,reg,mul,sub,add,div,Scalar.bind,outwardL_eq,outwardR_eq,feature_eq]
  rfl

theorem fineRow_ops :
    (fineRow I v f S x y).ops ≤ Fintype.card (FineKeys J S)*(S+10) := by
  apply table_ops
  intro i
  have h := feature_ops ((x i.1-(f i.1).c)/(f i.1).h) i.2
  simp only [reg,mul,sub,add,div,Scalar.bind,outwardL,outwardR]
  split_ifs <;> simp only <;> omega

variable [Fintype E] [DecidableEq E] {X : Type} [Fintype X]
    (μ : Law X) (xs rs : X → J → ℝ)

def certificate := table fun j => table fun e =>
  Scalar.sum univ fun i =>
    let l := if e = I.lo j then outwardL (v j (I.lo j)) (xs i j) (rs i j) else reg 0
    let u := if e = I.hi j then outwardR (v j (I.hi j)) (xs i j) (rs i j) else reg 0
    (reg (μ.w i)).mul (l.add u)

theorem certificate_eq :
    (certificate I v μ xs rs).val = I.cert v μ xs rs := by
  funext j e
  simp only [certificate,table,reg,Scalar.sum,mul,add,Cell.cert,Law.avg]
  apply sum_congr rfl
  intro i _
  unfold Cell.edge weightOne
  split_ifs <;> simp only [outwardL_eq,outwardR_eq]

theorem certificate_ops :
    (certificate I v μ xs rs).ops ≤ Fintype.card J*(Fintype.card E*(7*Fintype.card X)) := by
  apply table_ops
  intro j
  apply table_ops
  intro e
  rw [Nat.mul_comm 7]
  have fit (i : X) :
      (if e = I.lo j then outwardL (v j (I.lo j)) (xs i j) (rs i j) else reg 0).ops +
      (if e = I.hi j then outwardR (v j (I.hi j)) (xs i j) (rs i j) else reg 0).ops + 1 + 1 + 1 ≤ 7 := by
    unfold outwardL outwardR reg
    split_ifs <;> dsimp only <;> decide
  simpa only [Scalar.sum,reg,mul,add,zero_add,sum_const,card_univ,smul_eq_mul] using
    sum_le_sum (s := univ) fun i _ => fit i

end Scalar
open EAH Features
namespace Region
variable {J E A : Type} [Fintype J] [Fintype E] [Fintype A]
  {P : Problem J} {a : Atoms J A} {w : J → Law A} {g : Grid P a w E}

structure Sample (d : Region g) (n : ℕ) where
  guess : d.Rejection n
  x : J → ℝ
  row : J → ℝ
  grad : FineKeys J g.S → ℝ
  point : x = d.X n guess
  valid : row = P.G x
  stored : grad = (Scalar.fineRow d.I g.v d.fine g.S x row).val

variable [Nonempty J] (d : Region g) (n : ℕ) (steps : Enough g n)

omit [Fintype E] in
theorem Sample.correct (m : d.Sample n) (i : FineKeys J g.S) :
    m.grad i = (d.rows n steps).g m.guess i := by
  rw [m.stored,Scalar.fineRow_eq,m.valid,m.point]
  rfl

def saved : Rows (FineKeys J g.S) (d.Sample n) where
  c _ := 0
  g m := m.grad
  bounded m i := by rw [Sample.correct d n steps m i];exact (d.rows n steps).bounded _ _

omit [Fintype E] in
theorem saved_eq (m : d.Sample n) (q : FineGuess J) :
    (d.saved n steps).u m (flat g q) = d.payoff m.x q := by
  rw [m.point,← d.rows_eq n steps m.guess]
  simp only [Rows.u,saved,Sample.correct d n steps]
  rfl

end Region
end FixedPoint
