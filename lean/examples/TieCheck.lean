import FixedPoint
import Machine
import Legacy

/-! Test the inference that containment fixes the simplex readout at a
shared endpoint. This diagnostic leaves the online program unchanged. -/
noncomputable section
open Finset FixedPoint FixedPoint.Draft
namespace TieCheck
variable {r ζ : ℝ} (s : Shape r ζ) (C : Span)

def tagField (t : s.Tag) (x : ℝ) (i : s.Key) :=
  if i.1 = t then s.massAt (s.θ C t x) i.2 else 0

def probe (i : s.Key) : ℝ := if i.1.1 then -1 else 1

theorem valid (i : s.Key) : -2 ≤ probe s i ∧ probe s i ≤ 2 := by
  unfold probe
  split <;> norm_num

theorem readout (t : s.Tag) (x : ℝ) (h : s.a C t ≤ x ∧ x ≤ s.b C t) :
    Shape.dot (tagField s C t x) (probe s) = if t.1 then -1 else 1 := by
  have norm : ∑ i, tagField s C t x i = 1 := by
    obtain ⟨_,_,v⟩ := simplex (s.coordinate C t x h).1 s.n
    rw [Fintype.sum_prod_type]
    change ∑ j : s.Tag, ∑ a, (if j=t then s.massAt (s.θ C t x) a else 0) = 1
    simp only [← ite_sum_zero,Finset.sum_ite_eq',mem_univ,if_true,Fintype.sum_option]
    rw [add_comm]
    rwa [← Fin.sum_univ_eq_sum_range] at v
  have eq (i : s.Key) : tagField s C t x i * probe s i =
      tagField s C t x i * (if t.1 then -1 else 1) := by
    by_cases e : i.1 = t
    · simp [probe,e]
    · simp [tagField,e]
  unfold Shape.dot
  simp_rw [eq]
  rw [← Finset.sum_mul,norm,one_mul]

def enumeration (t : s.Tag) := t :: (Finset.univ.erase t).toList

theorem complete (t : s.Tag) : (enumeration s t).Nodup ∧ ∀ i, i ∈ enumeration s t := by
  unfold enumeration
  constructor
  · simp [Finset.nodup_toList]
  intro i
  by_cases e : i = t <;> simp [e]

theorem order_read (t : s.Tag) (x : ℝ) (h : s.a C t ≤ x ∧ x ≤ s.b C t) :
    let p := fun i => s.a C i ≤ x ∧ x ≤ s.b C i
    let selected := Scan.firstOn p (enumeration s t) ⟨t,(complete s t).2 t,h⟩
    Shape.dot (tagField s C selected.val x) (probe s) = if t.1 then -1 else 1 := by
  intro p selected
  have e : selected.val = t := by
    unfold selected enumeration
    rw [Scan.firstOn,dif_pos (show p t from h)]
  rw [e]
  exact readout s C t x h

theorem fields_differ (hk : 0 < s.k) :
    ∃ x : ℝ, C.mem x ∧ ∃ l q : s.Tag, s.b C l = x ∧ s.a C q = x ∧
      Shape.dot (tagField s C l x) (probe s) = 1 ∧
      Shape.dot (tagField s C q x) (probe s) = -1 := by
  let i : Fin (s.k+1) := ⟨1,by omega⟩
  let l : s.Tag := (false,i)
  let q : s.Tag := (true,i)
  have same : s.b C l = s.a C q := by
    simp [Shape.b,Shape.a,q,l,i,Shape.out,Shape.rad,Shape.μ]
    ring
  have h := s.geometry C l
  have g := s.geometry C q
  exact ⟨s.b C l,⟨h.1.trans h.2.1.le,h.2.2.1⟩,l,q,rfl,same.symm,
    readout s C l _ ⟨h.2.1.le,le_rfl⟩,
    readout s C q _ ⟨same.ge,same.le.trans g.2.1.le⟩⟩

#print axioms TieCheck.valid
#print axioms TieCheck.readout
#print axioms TieCheck.complete
#print axioms TieCheck.order_read
#print axioms TieCheck.fields_differ

end TieCheck
