import FixedPoint.RationalContract
import FixedPoint.RationalSimplex

noncomputable section
open Finset Real
namespace FixedPoint.RatGame.Inner


open EAH One.Paper
variable {J E : Type} [Fintype J] [Nonempty J] [DecidableEq J] [Fintype E] [DecidableEq E]
  {P : Data J} (s : Draft.Shape (P.p-1) P.z)
  (v : J → E → ℝ) (hv : ∀ j e, v j e ∈ Set.Icc (0:ℝ) 1) (I : Cell J E) (hi : I.Proper v)

def good (a : Sample s v hv I hi) := ∀ j, a.g j ∈ Q
def certQ (z : Boundary P v I) := ∀ j e, z.c j e ∈ Q

theorem tangentQ {a b x y : ℝ} (e : y ∈ Q) : tangent a b x y ∈ Q := by
  simp only [tangent,leftPart,rightPart,min_def,max_def]
  split_ifs <;> rational_data

omit [DecidableEq J] [Fintype E] [DecidableEq E] in
theorem response (a : RationalData P) (vs : ∀ j e, v j e ∈ Q)
    (q : Key s → ℝ) (hq : (B s).inside q) (dq : ∀ k, q k ∈ Q) :
    Sum.elim hit (fun z => good s v hv I hi z.val ∧ RationalRow (rows s v hv I hi) z.val)
      (answer s v hv I hi q hq).val := by
  let u := fun j => (s.respondI (cell v hv I hi j) (fun i => q (j,i))).val
  have e (j) : (cell v hv I hi j).a ∈ Q ∧ (cell v hv I hi j).b ∈ Q := ⟨vs j _,vs j _⟩
  have t (j) : (u j).t ∈ Q :=
    Local.answer s _ (e j) (Q.sub_mem a.p Q.one_mem) (fun i => dq (j,i))
  let x := point s v hv I hi u
  have xx (j) : x j ∈ Q := Local.physical s _ (e j) (t j)
  have rr := a.residual (cube s v hv I hi u) xx
  simp only [answer,query,Paid.map]
  split <;> split
  all_goals first | exact xx | refine ⟨rr,Q.zero_mem,fun i => ?_⟩
  all_goals
    exact Q.mul_mem (tangentQ (rr i.1))
      (Local.entry s _ (e i.1) (Q.sub_mem a.p Q.one_mem) (t i.1) _)

omit [DecidableEq J] in
theorem extractQ (z : Certificate (B s) (rows s v hv I hi) P.fee (steps s))
    (law : ∀ i, z.μ.w i ∈ Q) (samples : ∀ i, good s v hv I hi (z.ms i)) :
    certQ v I (extract s v hv I hi z) := by
  intro j e
  let xs := fun i => (z.ms i).x
  let gs := fun i => (z.ms i).g
  change (Scalar.certificate I v z.μ xs gs).val j e ∈ Q
  rw [Scalar.certificate_eq]
  unfold Cell.cert Law.avg
  apply Q.sum_mem
  intro i _
  apply Q.mul_mem (law i)
  have h : gs i j ∈ Q := samples i j
  simp only [Cell.edge,weightOne,leftPart,rightPart,min_def,max_def]
  split_ifs <;> rational_data


theorem playQ (a : RationalData P) (vs : ∀ j e, v j e ∈ Q) {O : Engine}
    (o : O.rational) :
    Sum.elim hit (certQ v I) (play s v hv I hi O).val := by
  let g := good s v hv I hi
  let res := O.play .fine (by intro i;norm_num [B]) (answer s v hv I hi)
    le_rfl le_rfl P.fp P.fs (by intro i;norm_num [B])
  have pass : Pass hit g res.val :=
    o .fine (by intro i;norm_num [B]) (answer s v hv I hi) le_rfl le_rfl P.fp P.fs (by intro i;norm_num [B]) hit g a.fee
      (by intro i;simp [B]) (response s v hv I hi a vs)
  change Sum.elim hit (certQ v I) (Sum.map id (extract s v hv I hi) res.val)
  generalize res.val = u at pass ⊢
  cases u with
  | inl x => exact (by simpa [Pass] using pass)
  | inr z => exact extractQ s v hv I hi z pass.1 pass.2

end FixedPoint.RatGame.Inner
