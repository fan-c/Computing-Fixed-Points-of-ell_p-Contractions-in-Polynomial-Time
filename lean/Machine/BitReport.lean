import Machine.BitPolynomial

noncomputable section
open Finset
namespace FixedPoint.Bits
open Tariff RatGame
variable {b : Size} {A : API} {R : Ports} {n j q l r s : ℕ}
    {J : Type} {x : J → ℝ}

/-- The report refers to the named program. The program, its frame and
the endpoint are fixed before evaluating the register and cost claims. -/
structure Job (b : Size) (s r : ℕ) (A : API) (R : Ports)
    (x : J → ℝ) (n q l j : ℕ) where
  code : Code b (scaleBand b s r) A R n q l (fun T => ∀ k, x k ∈ₚ T) 0 j
  ext : Device (scaleBand b s r) A
  inputs : fits R (width b s r 0)
  depth : j ≤ 32
  amount : n ≤ b.H^104

namespace Job
variable (a : Job b s r A R x n q l j)

def data := a.code.execute a.ext.ideal a.ext.tape (by omega) a.inputs a.depth
def bill (c : ℕ) := tariff a.code a.ext a.inputs a.depth c
def read (k : J) : x k ∈ₚ a.data.cells :=
  a.data.labels a.inputs (Nat.zero_le _) k

def certified (c : ℕ) :=
  (∀ k, encoded (width b s r j) (x k)) ∧
  (∀ k, Nonempty (x k ∈ₚ a.data.cells)) ∧
  a.data.steps ≤ n ∧ (a.bill c).visits ≤ 2*n ∧ (a.bill c).ticks ≤ polynomial b s r c ∧
  Fintype.card a.data.key + 2 ≤ slots b n ∧
  ∃ t : a.data.key → ℚ, (∀ k, (t k:ℝ) = a.data.value k) ∧
    (∑ k, (digits (Fintype.equivFin a.data.key k).val + word (t k) + 10)) ≤
      region (width b s r 32) (slots b n)

theorem verify (c : ℕ) : a.certified c :=
  ⟨fun k => encode (a.read k).2.down,fun k => ⟨a.read k⟩,a.data.limit,
    (a.bill c).visitLimit,charge a.code a.ext a.inputs a.depth a.amount,
    (a.bill c).addresses,storedTape a.code a.ext a.inputs a.depth⟩

/-- Every finite bit trace refining these visits inherits the bound.
This quantifies over local primitive costs, including any below-budget
subroutine time. It does not postulate a bound on the whole trace. -/
theorem simulate (c : ℕ)
    (ticks : Fin ((a.bill c).visits+b.H+4) → ℕ)
    (localBound : ∀ i, ticks i ≤ visitFee (width b s r 32) (slots b n) c) :
    ∑ i, ticks i ≤ polynomial b s r c := by
  have u := sum_le_sum (s:=univ) (fun i _ => localBound i)
  rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at u
  exact u.trans (charge a.code a.ext a.inputs a.depth a.amount)

end Job

variable [Fintype J] [Nonempty J] [DecidableEq J]

namespace EndOne
open One One.Paper Tariff.Signed Tariff.Signed.Tape
variable (P : Input J) (L : BasicLP) (i : ℕ) (r : ℕ) (snapInput : Bool)

def size := i+seedSize P
def band := scaleBand (capacity P) (size P i) r
def path := Signed.solve L (feedback P (.grid snapInput))

def job (he : Short i P.ε) :
    let z := path P L snapInput
    Job (capacity P) (size P i) r (Services (band P i r) P (.grid snapInput) L)
      (Ports.one P.ε) z.x ((capacity P).H^50) z.q (z.n*(plan P).K) 14 := by
  have w : seedSize P ≤ (band P i r).W 0 :=
    (Nat.le_add_left _ i).trans seed
  have y := he.up (show i ≤ (band P i r).W 0 from (Nat.le_add_right _ _).trans seed)
  have g := Tape.rounded (Tariff.Signed.fits P) snapInput
  have o : BasicSize (band P i r) := cramer_size (capacity P) (size P i) r
  exact ⟨Tape.compute _ L P w y g o,⟨meets o g,signedTape o g⟩,fun v => v.down.symm ▸ y,
    by decide,(capacity P).grow (by decide)⟩

theorem headline (he : Short i P.ε) (c : ℕ) :
    let z := path P L snapInput
    let a := job P L i r snapInput he
    InCube z.x ∧ One.dist₁ (P.F z.x) z.x ≤ P.ε ∧
    (∀ j, Short (Signed.spanBits P) (z.x j)) ∧
    z.q ≤ rounds P*perRound P ∧ z.n*(plan P).K ≤ rounds P*(plan P).K ∧
    (plan P).bits ≤ (capacity P).H ∧ a.certified c := by
  obtain ⟨x,s,e,_,l,q⟩ := Signed.answer L (feedback P (.grid snapInput))
  exact ⟨x,e,s,q,l,Nat.le_of_succ_le (Tariff.Signed.fits P).precision,Job.verify _ _⟩

end EndOne

namespace EndFinite
open Tariff.Finite Tariff.Finite.Machine
variable (P : Problem J) (O : Engine) (i r : ℕ) (copy : Bool)

def input := rounded P copy
def size := i+Game.size (input P copy)
def band := scaleBand (capacity (input P copy)) (size P i copy) r
def path := Design.fixedRun (input P copy) O

omit [DecidableEq J] in
theorem reply (x) (hx : InCube x) (j) :
    Short (capacity (input P copy)).H ((input P copy).O x j) :=
  (dyadic ((input P copy).cube _ hx j) (grid_value P copy hx j)).up
    (Nat.le_of_succ_le (Tariff.Finite.fits (input P copy)).bits)

def job (hp : Short i P.p) (he : Short i P.ε)
    (h : Distribution (band P i r copy) O) :
    let F := input P copy
    let s := Design.scale F
    let z := path P O copy
    Job (capacity F) (size P i copy) r (Machine.Coarse (band P i r copy) F copy O)
      (Ports.pair P.p P.ε) z.val.val ((capacity F).H^100)
      (F.rounds*Drive.queries s) (F.rounds*Drive.programs s) 18 := by
  let D := band P i r copy
  have w : Game.size (input P copy) ≤ D.W 0 := (Nat.le_add_left _ i).trans seed
  have t : i ≤ D.W 0 := (Nat.le_add_right _ _).trans seed
  have g : Meets D (Queries (input P copy) copy) := queries_ok (reply P copy)
  have d : Transport D ((capacity (input P copy)).H+1) (Queries (input P copy) copy) :=
    queryTape (reply P copy)
  refine ⟨Machine.compute (grid:=copy) O (input P copy) w (hp.up t) (he.up t),
    ⟨request_ok h (request_ok h g),cache h (request_ok h g) (cache h g d)⟩,?_,
    by decide,(capacity _).grow (by decide)⟩
  intro x v
  rcases v with v|v
  · rw [v.down];exact hp.up t
  · rw [v.down];exact he.up t

theorem headline (hp : Short i P.p) (he : Short i P.ε)
    (h : Distribution (band P i r copy) O) (c : ℕ) :
    let F := input P copy
    let z := path P O copy
    let l := Drive.sizes z.log
    let a := job P O i r copy hp he h
    InCube z.val.val ∧ dp P.p (P.F₀ z.val.val) z.val.val ≤ P.ε ∧
    (l.queries:ℝ) ≤ F.bound 742 ∧ (l.programs:ℝ) ≤ F.bound 744 ∧
    l.fits (Drive.cols (Design.scale F)) (Drive.rows (Design.scale F)) ∧
    (Drive.cols (Design.scale F):ℝ) ≤ F.bound 368 ∧
    (Drive.rows (Design.scale F):ℝ) ≤ F.bound 369 ∧
    F.bits ≤ (capacity F).H ∧ ((capacity F).H:ℝ) ≤ F.bound 401 ∧ a.certified c := by
  let F := input P copy
  obtain ⟨x,e,q,l,f,u,v⟩ := Design.fixedHeadline F O
  have cap : ((capacity F).H:ℝ) ≤ F.bound 401 := by simpa using limit F 1
  exact ⟨x,e,q,l,f,u,v,Nat.le_of_succ_le (Tariff.Finite.fits F).bits,cap,Job.verify _ _⟩

end EndFinite
end FixedPoint.Bits
