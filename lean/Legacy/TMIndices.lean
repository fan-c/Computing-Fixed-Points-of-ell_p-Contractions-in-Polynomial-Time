import Legacy.TMFrames

namespace FixedPoint.TM
open Bits
variable {w : ℕ} {I J : Type}

/-- The interpreter's finite loops use numeric ordinals. -/
def rows (m d : ℕ) : List (ℕ × ℕ) :=
  (List.range m).flatMap fun i => (List.range d).map (fun j => (i,j))

def slot (w i : ℕ) := i*span w

noncomputable def ordinal [Fintype I] (i : I) := (Fintype.equivFin I i).val

theorem ordinals [Fintype I] : (Build.order I).map ordinal = List.range (Fintype.card I) := by
  apply List.ext_getElem
  · simp
  · intro i a b
    simp only [List.getElem_map,Build.order,List.getElem_ofFn,List.getElem_range,ordinal]
    rw [Equiv.apply_symm_apply]

theorem rectangular [Fintype I] [Fintype J] :
    ((Build.order I) ×ˢ (Build.order J)).map (fun p => (ordinal p.1,ordinal p.2)) =
      rows (Fintype.card I) (Fintype.card J) := by
  unfold rows
  rw [← ordinals (I:=I),← ordinals (I:=J)]
  simp [SProd.sprod,List.product,List.map_flatMap,List.flatMap_map,Function.comp_def]

theorem rows_count (m d : ℕ) : (rows m d).length = m*d := by
  change ((List.range m) ×ˢ (List.range d)).length = _
  rw [List.length_product,List.length_range,List.length_range]

theorem vector_index [DecidableEq I] {f : I → ℝ} (a : ∀ i, Short w (f i))
    (l : List I) (i : I) (h : i ∈ l) :
    ((Vector.ordered a l).atKey ⟨i,h⟩).offset = slot w (l.idxOf i) := by
  induction l with
  | nil => contradiction
  | cons j l ih =>
    by_cases e : i = j
    · subst i
      simp [Vector.ordered,Vector.pair,Vector.singleton,Ref.keep,Ref.here,slot]
    · have t := ih ((List.mem_cons.mp h).resolve_left e)
      rw [List.idxOf_cons_ne _ (Ne.symm e)]
      simp [Vector.ordered,e,Vector.pair,Ref.shift,Vector.singleton,slot,Nat.succ_mul,add_comm] at *
      exact t

theorem vector_slot [Fintype I] {f : I → ℝ} (a : ∀ i, Short w (f i)) (i : I) :
    ((Vector.of a).atKey i).offset = slot w (ordinal i) := by
  classical
  change ((Vector.ordered a (Build.order I)).atKey ⟨i,Build.covers i⟩).offset = _
  rw [vector_index]
  have nd : (Build.order I).Nodup := List.nodup_ofFn.mpr (Fintype.equivFin I).symm.injective
  have lt : ordinal i < (Build.order I).length := by simp [ordinal]
  have eq : (Build.order I)[ordinal i] = i := by
    simp only [Build.order,List.getElem_ofFn,ordinal]
    exact (Fintype.equivFin I).symm_apply_apply i
  have g := List.idxOf_getElem nd _ lt
  rw [eq] at g
  rw [g]

end FixedPoint.TM
