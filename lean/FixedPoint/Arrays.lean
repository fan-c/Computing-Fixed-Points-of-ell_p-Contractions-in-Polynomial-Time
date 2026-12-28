import FixedPoint.Algorithm
import FixedPoint.SignedTables

/-! Explicit coefficient matrices for the two exact LP primitives. All
columns are unrestricted reals. The rows include signs and normalization.
Permitted support indices get a redundant zero row. -/
noncomputable section
open Finset
namespace FixedPoint.Arrays
open EAH
variable {I A J R C : Type} [Fintype I] [Fintype A] [Fintype J] [Fintype C]

structure Constraint (C : Type) where
  values : C → ℝ
  equality : Bool
  rhs : ℝ

def dot (x y : C → ℝ) := ∑ i, x i * y i
def Constraint.holds (c : Constraint C) (x : C → ℝ) :=
  if c.equality then dot x c.values = c.rhs else dot x c.values ≤ c.rhs

def feasible (M : R → Constraint C) (x : C → ℝ) := ∀ r, (M r).holds x

def basis (i : C) (v : ℝ) (j : C) : ℝ := by
  classical
  exact if j = i then v else 0

theorem at_index (x : C → ℝ) (i : C) (v : ℝ) : dot x (basis i v) = x i*v := by
  classical
  simp [dot,basis,mul_ite]

theorem at_zero (x : C → ℝ) : dot x 0 = 0 := by simp [dot]
theorem at_one (x : C → ℝ) : dot x (fun _ => 1) = ∑ i, x i := by simp [dot]

abbrev LawRow (A J : Type) := A ⊕ A ⊕ J ⊕ Bool

def lawMatrix (D : Simplex.Data A J) (s : Finset A) : LawRow A J → Constraint A := by
  classical
  exact fun
    | .inl i => ⟨basis i (-1),false,0⟩
    | .inr (.inl i) => ⟨basis i (if i ∈ s then 0 else 1),true,0⟩
    | .inr (.inr (.inl j)) => ⟨fun i => D.v i j,true,D.rhs j⟩
    | .inr (.inr (.inr false)) => ⟨fun _ => 1,true,1⟩
    | .inr (.inr (.inr true)) => ⟨D.penalty,false,D.cap⟩

omit [Fintype J] in
theorem law_format (D : Simplex.Data A J) (s : Finset A) (x : A → ℝ) :
    feasible (lawMatrix D s) x ↔ ∃ μ : Law A, μ.w = x ∧ D.feasible s μ := by
  classical
  simp only [feasible,LawRow,Sum.forall,Bool.forall_bool,Constraint.holds,lawMatrix,
    at_index,at_one,Bool.false_eq_true,if_false,if_true,mul_neg,mul_one,neg_nonpos]
  constructor
  · rintro ⟨pos,supp,avg,total,cap⟩
    let μ : Law A := ⟨x,pos,total⟩
    refine ⟨μ,rfl,⟨avg,cap⟩,?_⟩
    intro i hi
    by_contra miss
    have e : x i = 0 := by simpa [miss] using supp i
    exact (mem_filter.mp hi).2.ne e.symm
  · rintro ⟨μ,rfl,⟨avg,cap⟩,supp⟩
    refine ⟨μ.pos,fun i => ?_,avg,μ.total,cap⟩
    split
    · ring
    · next h =>
      rw [mul_one]
      exact le_antisymm (le_of_not_gt (fun hi => h (supp (mem_filter.mpr ⟨mem_univ i,hi⟩)))) (μ.pos i)

omit [Fintype J] in
theorem law_optimum (D : Simplex.Data A J) (s : Finset A) (c : A → ℝ) (μ : Law A) :
    D.optimal s c μ ↔ feasible (lawMatrix D s) μ.w ∧
      ∀ x, feasible (lawMatrix D s) x → dot μ.w c ≤ dot x c := by
  constructor
  · intro h
    refine ⟨(law_format D s _).mpr ⟨μ,rfl,h.1⟩,?_⟩
    intro x hx
    obtain ⟨ν,rfl,hν⟩ := (law_format D s x).mp hx
    exact h.2 ν hν
  · rintro ⟨h,f⟩
    obtain ⟨ν,e,v⟩ := (law_format D s _).mp h
    have : ν = μ := by cases ν;cases μ;cases e;rfl
    exact ⟨this ▸ v,fun σ hs => f σ.w ((law_format D s _).mpr ⟨σ,rfl,hs⟩)⟩

theorem law_size (A J : Type) [Fintype A] [Fintype J] :
    Fintype.card (LawRow A J) = Simplex.rows (Fintype.card A) (Fintype.card J) := by
  simp only [LawRow,Fintype.card_sum,Fintype.card_bool,Simplex.rows]
  omega

abbrev Columns (I A : Type) := I ⊕ Unit ⊕ A ⊕ I ⊕ I
abbrev Rows (I A : Type) := (Bool × I) ⊕ A ⊕ A ⊕ (Bool × I) ⊕ I ⊕ Bool

def pack (b : I → ℝ) (v : ℝ) (w : A → ℝ) (p m : I → ℝ) : Columns I A → ℝ :=
  Sum.elim b (Sum.elim (fun _ => v) (Sum.elim w (Sum.elim p m)))

omit [Fintype I] [Fintype A] in
theorem unpack (x : Columns I A → ℝ) :
    ∃ b v w p m, x = pack b v w p m := by
  refine ⟨fun i => x (.inl i),x (.inr (.inl ())),fun i => x (.inr (.inr (.inl i))),
    fun i => x (.inr (.inr (.inr (.inl i)))),fun i => x (.inr (.inr (.inr (.inr i)))),?_⟩
  funext i
  rcases i with i|(_|i|i|i) <;> rfl

theorem combined (b b' : I → ℝ) (v v' : ℝ) (w w' : A → ℝ) (p m p' m' : I → ℝ) :
    dot (pack b v w p m) (pack b' v' w' p' m') =
    dot b b' + (v*v' + (dot w w' + (dot p p' + dot m m'))) := by
  simp [dot,pack,Columns,Fintype.sum_sum_type]

def matrix (P : Box I) (U : EAH.Rows I A) : Rows I A → Constraint (Columns I A)
  | .inl (false,i) => ⟨pack (basis i (-1)) 0 0 0 0,false,-P.lo i⟩
  | .inl (true,i) => ⟨pack (basis i 1) 0 0 0 0,false,P.hi i⟩
  | .inr (.inl a) => ⟨pack (fun i => -U.g a i) 1 0 0 0,false,U.c a⟩
  | .inr (.inr (.inl a)) => ⟨pack 0 0 (basis a (-1)) 0 0,false,0⟩
  | .inr (.inr (.inr (.inl (false,i)))) => ⟨pack 0 0 0 (basis i (-1)) 0,false,0⟩
  | .inr (.inr (.inr (.inl (true,i)))) => ⟨pack 0 0 0 0 (basis i (-1)),false,0⟩
  | .inr (.inr (.inr (.inr (.inl i)))) =>
      ⟨pack 0 0 (fun a => U.g a i) (basis i (-1)) (basis i 1),true,0⟩
  | .inr (.inr (.inr (.inr (.inr false)))) => ⟨pack 0 0 (fun _ => 1) 0 0,true,1⟩
  | .inr (.inr (.inr (.inr (.inr true)))) =>
      ⟨pack 0 (-1) U.c P.hi (fun i => -P.lo i),true,0⟩

theorem pair_size (I A : Type) [Fintype I] [Fintype A] :
    Fintype.card (Columns I A) = pairVariables (Fintype.card I) (Fintype.card A) ∧
    Fintype.card (Rows I A) = pairConstraints (Fintype.card I) (Fintype.card A) := by
  simp only [Columns,Rows,Fintype.card_sum,Fintype.card_prod,Fintype.card_bool,
    Fintype.card_unit,pairVariables,pairConstraints]
  omega

theorem dot_neg (x y : C → ℝ) : dot x (fun i => -y i) = -dot x y := by
  simp [dot,Finset.sum_neg_distrib]

theorem check_pair (P : Box I) (U : EAH.Rows I A)
    (b : I → ℝ) (v : ℝ) (w : A → ℝ) (p m : I → ℝ) :
    feasible (matrix P U) (pack b v w p m) ↔
      P.inside b ∧ (∀ a, v ≤ U.u a b) ∧ (∀ a, 0 ≤ w a) ∧
      (∀ i, 0 ≤ p i) ∧ (∀ i, 0 ≤ m i) ∧
      (∀ i, dot w (fun a => U.g a i) = p i - m i) ∧
      (∑ a, w a) = 1 ∧
      dot w U.c + ∑ i, (P.hi i * p i - P.lo i * m i) = v := by
  simp only [feasible,Rows,Sum.forall,Prod.forall,Bool.forall_bool,Constraint.holds,
    matrix,combined,at_zero,at_one,at_index,dot_neg,Bool.false_eq_true,if_false,if_true,
    mul_zero,mul_one,mul_neg,zero_add,add_zero,neg_nonpos,neg_le_neg_iff]
  have coeff (a : A) : U.u a b = U.c a + dot b (U.g a) := by
    simp [EAH.Rows.u,dot,mul_comm]
  have total : ∑ i, (P.hi i * p i - P.lo i * m i) = dot p P.hi - dot m P.lo := by
    simp [Finset.sum_sub_distrib,dot,mul_comm]
  simp only [coeff,total]
  constructor
  · rintro ⟨⟨hl,hu⟩,r,pos,⟨pp,mp⟩,bal,mass,e⟩
    refine ⟨fun i => ⟨hl i,hu i⟩,fun a => ?_,pos,pp,mp,fun i => ?_,mass,?_⟩
    · linarith [r a]
    · linarith [bal i]
    · linarith
  · rintro ⟨hb,r,pos,pp,mp,bal,mass,e⟩
    refine ⟨⟨fun i => (hb i).1,fun i => (hb i).2⟩,fun a => ?_,pos,⟨pp,mp⟩,fun i => ?_,mass,?_⟩
    · linarith [r a]
    · linarith [bal i]
    · linarith

def encode {P : Box I} {U : EAH.Rows I A} (z : Pair P U) :=
  pack z.b z.s z.μ.w z.plus z.minus

theorem encoded {P : Box I} {U : EAH.Rows I A} (z : Pair P U) :
    feasible (matrix P U) (encode z) :=
  (check_pair P U _ _ _ _ _).mpr
    ⟨z.feasible,z.rows,z.μ.pos,z.ppos,z.mpos,z.balance,z.μ.total,z.strong⟩

def decode (P : Box I) (U : EAH.Rows I A) (x : Columns I A → ℝ)
    (h : feasible (matrix P U) x) : Pair P U := by
  let b := fun i => x (.inl i)
  let v := x (.inr (.inl ()))
  let w := fun a => x (.inr (.inr (.inl a)))
  let p := fun i => x (.inr (.inr (.inr (.inl i))))
  let m := fun i => x (.inr (.inr (.inr (.inr i))))
  have e : x = pack b v w p m := by
    funext i
    rcases i with i|(_|i|i|i) <;> rfl
  rw [e] at h
  have hf := (check_pair P U b v w p m).mp h
  exact ⟨b,v,hf.1,hf.2.1,⟨w,hf.2.2.1,hf.2.2.2.2.2.2.1⟩,
    p,m,hf.2.2.2.1,hf.2.2.2.2.1,hf.2.2.2.2.2.1,hf.2.2.2.2.2.2.2⟩

theorem pair_format (P : Box I) (U : EAH.Rows I A) (x : Columns I A → ℝ) :
    feasible (matrix P U) x ↔ ∃ z : Pair P U, encode z = x := by
  constructor
  · intro h
    refine ⟨decode P U x h,?_⟩
    funext i
    rcases i with i|(_|i|i|i) <;> rfl
  · rintro ⟨z,rfl⟩
    exact encoded z

def optimal (M : R → Constraint C) (c x : C → ℝ) :=
  feasible M x ∧ ∀ y, feasible M y → dot x c ≤ dot y c

/-- An ordinary solver, called only on inputs with an attained optimum.
The attainment proof has no computational content. -/
structure Backend where
  minimize : ∀ {C R : Type} [Fintype C] [Fintype R] (M : R → Constraint C)
    (c : C → ℝ), (∃ x, optimal M c x) → {x // optimal M c x}

theorem backend_exists : Nonempty Backend :=
  ⟨⟨fun _ _ h => ⟨Classical.choose h,Classical.choose_spec h⟩⟩⟩

/-! Coefficient generation. Input tables (bounds, slopes, constants,
allowed-index bits and the objective vector) are already in registers.
Indexing, branching on a tag and reading an entry are free. A single
real negation uses subtraction. Indicators reserve one comparison. -/
namespace Assembly
open Scalar

structure Row (C : Type) where
  elem : C → Scalar ℝ
  eq : Bool
  target : Scalar ℝ

def Row.read (r : Row C) : Scalar (Constraint C) :=
  (table r.elem).bind fun v =>
    r.target.bind fun t => reg ⟨v,r.eq,t⟩

def assemble [Fintype R] (f : R → Row C) (c : C → ℝ) :=
  (table fun r => (f r).read).bind fun M =>
    (table fun i => reg (c i)).bind fun v => reg (M,v)

theorem bound [Fintype R] (f : R → Row C) (c : C → ℝ)
    (he : ∀ r i, ((f r).elem i).ops ≤ 2) (ht : ∀ r, (f r).target.ops ≤ 1) :
    (assemble f c).ops ≤ Cost.matrix (Fintype.card C) (Fintype.card R) := by
  have h : ∀ r, (f r).read.ops ≤ Fintype.card C*2+1 := by
    intro r
    simpa only [Row.read,Scalar.bind,reg,add_zero] using
      Nat.add_le_add (table_ops (he r)) (ht r)
  have e := table_ops h
  unfold assemble
  simp only [Scalar.bind,reg,table,sum_const_zero,add_zero,Cost.matrix] at e ⊢
  nlinarith

def indicator (i : C) (v : ℝ) (j : C) : Scalar ℝ :=
  ⟨basis i v j,1⟩

def laws (D : Simplex.Data A J) (s : Finset A) : LawRow A J → Row A := by
  classical
  exact fun
    | .inl i => ⟨indicator i (-1),false,reg 0⟩
    | .inr (.inl i) => ⟨indicator i (if i ∈ s then 0 else 1),true,reg 0⟩
    | .inr (.inr (.inl j)) => ⟨fun i => reg (D.v i j),true,reg (D.rhs j)⟩
    | .inr (.inr (.inr false)) => ⟨fun _ => reg 1,true,reg 1⟩
    | .inr (.inr (.inr true)) => ⟨fun i => reg (D.penalty i),false,reg D.cap⟩

theorem law_assembly (D : Simplex.Data A J) (s : Finset A) (c : A → ℝ) :
    (assemble (laws D s) c).val = (lawMatrix D s,c) ∧
    (assemble (laws D s) c).ops ≤ Cost.matrix (Fintype.card A)
      (Simplex.rows (Fintype.card A) (Fintype.card J)) := by
  constructor
  · change (fun r => ((laws D s r).read).val, c) = _
    congr 1
    funext r
    rcases r with _|_|_|(_|_) <;> rfl
  · rw [← law_size]
    apply bound
    · intro r i
      rcases r with _|_|_|(_|_) <;> simp [laws,reg,indicator]
    · intro r
      rcases r with _|_|_|(_|_) <;> simp [laws,reg]

def neg (v : ℝ) := (reg 0).sub (reg v)

def parts (b : I → Scalar ℝ) (v : ℝ) (w : A → Scalar ℝ) (p m : I → Scalar ℝ) :
    Columns I A → Scalar ℝ :=
  Sum.elim b (Sum.elim (fun _ => reg v) (Sum.elim w (Sum.elim p m)))

def nil {T : Type} (_ : T) := reg (0:ℝ)

def pairs (P : Box I) (U : EAH.Rows I A) : Rows I A → Row (Columns I A)
  | .inl (false,i) => ⟨parts (indicator i (-1)) 0 nil nil nil,false,neg (P.lo i)⟩
  | .inl (true,i) => ⟨parts (indicator i 1) 0 nil nil nil,false,reg (P.hi i)⟩
  | .inr (.inl a) => ⟨parts (fun i => neg (U.g a i)) 1 nil nil nil,false,reg (U.c a)⟩
  | .inr (.inr (.inl a)) => ⟨parts nil 0 (indicator a (-1)) nil nil,false,reg 0⟩
  | .inr (.inr (.inr (.inl (false,i)))) => ⟨parts nil 0 nil (indicator i (-1)) nil,false,reg 0⟩
  | .inr (.inr (.inr (.inl (true,i)))) => ⟨parts nil 0 nil nil (indicator i (-1)),false,reg 0⟩
  | .inr (.inr (.inr (.inr (.inl i)))) =>
      ⟨parts nil 0 (fun a => reg (U.g a i)) (indicator i (-1)) (indicator i 1),true,reg 0⟩
  | .inr (.inr (.inr (.inr (.inr false)))) =>
      ⟨parts nil 0 (fun _ => reg 1) nil nil,true,reg 1⟩
  | .inr (.inr (.inr (.inr (.inr true)))) =>
      ⟨parts nil (-1) (fun a => reg (U.c a)) (fun i => reg (P.hi i))
        (fun i => neg (P.lo i)),true,reg 0⟩

theorem pair_assembly (P : Box I) (U : EAH.Rows I A) :
    (assemble (pairs P U) 0).val = (matrix P U,0) ∧
    (assemble (pairs P U) 0).ops ≤ Cost.matrix
      (pairVariables (Fintype.card I) (Fintype.card A))
      (pairConstraints (Fintype.card I) (Fintype.card A)) := by
  constructor
  · change (fun r => ((pairs P U r).read).val, (0 : Columns I A → ℝ)) = _
    congr 1
    funext r
    rcases r with ⟨(_|_),i⟩|a|a|⟨(_|_),i⟩|i|(_|_) <;>
      simp only [pairs,Row.read,Scalar.bind,table,reg,neg,Scalar.sub,zero_sub,matrix] <;>
      congr 1 <;> funext j <;> rcases j with _|_|_|_|_ <;>
      simp [parts,pack,indicator,nil,reg]
  · rw [← (pair_size I A).1,← (pair_size I A).2]
    apply bound
    · intro r j
      rcases r with ⟨(_|_),i⟩|a|a|⟨(_|_),i⟩|i|(_|_) <;>
        rcases j with _|_|_|_|_ <;> simp [pairs,parts,indicator,nil,reg,neg,Scalar.sub]
    · intro r
      rcases r with ⟨(_|_),i⟩|a|a|⟨(_|_),i⟩|i|(_|_) <;> simp [pairs,reg,neg,Scalar.sub]

end Assembly

def Backend.call [Fintype R] (O : Backend) (f : R → Assembly.Row C) (c : C → ℝ)
    {M : R → Constraint C}
    (e : (Assembly.assemble f c).val = (M,c))
    (ok : ∃ x, optimal M c x) : {x // optimal M c x} := by
  let t := (Assembly.assemble f c).val
  have eq : t = (M,c) := e
  have h : ∃ x, optimal t.1 t.2 x := by rw [eq];exact ok
  let y := O.minimize t.1 t.2 h
  refine ⟨y.val,?_⟩
  have q : ∀ a, optimal t.1 t.2 a → optimal M c a := by
    rw [eq]
    exact fun _ h => h
  exact q _ y.property

def Backend.laws (O : Backend) : Simplex.Solver where
  solve D s c h := by
    have ok : ∃ x, optimal (lawMatrix D s) c x := by
      obtain ⟨μ,hμ⟩ := Simplex.attainable D s c h
      exact ⟨μ.w,(law_optimum D s c μ).mp hμ⟩
    let z := O.call (Assembly.laws D s) c (Assembly.law_assembly D s c).1 ok
    have hμ : (∀ a, 0 ≤ z.val a) ∧ ∑ a, z.val a = 1 := by
      obtain ⟨μ,e,_⟩ := (law_format D s _).mp z.property.1
      rw [← e]
      exact ⟨μ.pos,μ.total⟩
    let μ : Law _ := ⟨z.val,hμ.1,hμ.2⟩
    exact ⟨μ,(law_optimum D s c μ).mpr z.property⟩

def Backend.oracle (O : Backend) : Oracle where
  simplex := O.laws
  pair P U h := by
    have ok : ∃ x, optimal (matrix P U) 0 x := by
      obtain ⟨z⟩ := h
      exact ⟨encode z,encoded z,fun _ _ => by simp only [at_zero,le_refl]⟩
    let x := O.call (Assembly.pairs P U) 0 (Assembly.pair_assembly P U).1 ok
    exact decode P U x.val x.property.1

theorem run_spec [Nonempty J] [DecidableEq J] (P : Instance J) (O : Backend) :
    let r := P.run O.oracle
    InCube r.x ∧ dp P.p (P.F r.x) r.x ≤ P.ε ∧ P.cost r :=
  P.run_spec O.oracle

end FixedPoint.Arrays
