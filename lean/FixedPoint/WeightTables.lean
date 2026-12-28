import FixedPoint.Generate

/-! Sort distinct keys by rank, evaluate the previous rounds' product on
the open intervals and store the resulting weights before any CDF reads. -/
noncomputable section
open Finset
namespace FixedPoint
namespace Profile
open Scalar
variable (p : Profile)

def ranks := table fun x : ↥p.keys =>
  (⟨(p.keys.filter (fun y => y < x.val)).card,2*p.keys.card⟩ : Scalar ℕ)

theorem ranks_eq (i : Fin p.keys.card) :
    (p.ranks.val (p.keys.orderIsoOfFin rfl i)) = i.val := by
  have h : p.keys.filter (fun y => y < p.node i) = (Iio i).image p.node := by
    ext x
    constructor
    · intro e
      obtain ⟨hx,lt⟩ := mem_filter.mp e
      obtain ⟨k,rfl⟩ := p.index hx
      exact mem_image.mpr ⟨k,mem_Iio.mpr (p.ordered.lt_iff_lt.mp lt),rfl⟩
    · intro e
      obtain ⟨k,hk,rfl⟩ := mem_image.mp e
      exact mem_filter.mpr ⟨(p.keys.orderIsoOfFin rfl k).property,p.ordered (mem_Iio.mp hk)⟩
  change (p.keys.filter (fun y => y < p.node i)).card = i.val
  rw [h,card_image_of_injective _ p.ordered.injective,Fin.card_Iio]

def orderedKeys := p.ranks.bind fun r =>
  table fun i : Fin p.keys.card => Scalar.sum univ fun x : ↥p.keys =>
    (⟨if r x = i.val then x.val else 0,1⟩ : Scalar ℝ)

theorem ordered_eq (i : Fin p.keys.card) : p.orderedKeys.val i = p.node i := by
  simp only [orderedKeys,Scalar.bind,table,Scalar.sum]
  rw [sum_eq_single (p.keys.orderIsoOfFin rfl i)]
  · rw [p.ranks_eq,if_pos rfl];rfl
  · intro x _ h
    obtain ⟨j,rfl⟩ := (p.keys.orderIsoOfFin rfl).surjective x
    rw [p.ranks_eq,if_neg (fun eq => h (congrArg _ (Fin.ext eq)))]
  · simp

theorem ordered_ops : p.orderedKeys.ops = 4*p.keys.card^2 := by
  simp only [orderedKeys,ranks,Scalar.bind,table,Scalar.sum,sum_const,card_univ,
    Fintype.card_coe,Fintype.card_fin,smul_eq_mul]
  ring

end Profile

namespace Store
open Scalar
variable {J : Type} [Fintype J] {P : Problem J} {b : State J} {t : ℕ} (a : Store P b t)

def values (j : J) :=
  let p := a.axis j
  p.orderedKeys.bind fun u =>
    table fun k : Fin p.n =>
      (middle (u ⟨k.val,k.isLt.trans p.last⟩)
        (u ⟨k.val+1,lt_of_le_of_lt k.isLt p.last⟩)).bind (a.value j)

theorem values_eq (j : J) (k : Fin (a.axis j).n) :
    (a.values j).val k = (a.axis j).weight k.val := by
  let p := a.axis j
  simp only [values,Scalar.bind,table,Profile.ordered_eq,a.exactValue,
    middle,reg,add,div,Profile.weight]
  rw [Profile.edge,dif_pos (k.isLt.trans p.last),Profile.edge,
    dif_pos (lt_of_le_of_lt k.isLt p.last)]

def prepareOps := ∑ j, (a.values j).ops

open Partition
def tree (j : J) (R : ℝ) :=
  Split.root P.B P.K R (a.models j).median.val (a.axis j).measure P.H

def splitOps := ∑ j, ((a.tree j P.K).ops + (a.tree j P.N).ops)

end Store
end FixedPoint
