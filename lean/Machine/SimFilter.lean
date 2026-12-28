import Machine.SimExpand

noncomputable section
namespace FixedPoint.Online.Proof.Walk
open One One.Paper Bits.Signed Cells
variable {S : Type} {p : Env S} [NeZero p.x.d] {P : One.Input (Fin p.x.d)}
  {w : Fin p.x.d → Raw} {a : Point S}

abbrev Last (P : One.Input (Fin p.x.d)) (w : Fin p.x.d → Raw) :=
  Layer (p:=p) P w (plan P).K

def accepted (a : Point S) (i : ℕ) := num a "cutoff" ≤ Cells.mass a i

/-- Position the retained atoms in the old cloud array, without
renumbering equal lattice points or imposing a tie rule. -/
structure Ranks (a : Point S) (m : ℕ) (I : Type) where
  position : I → ℕ
  inject : Function.Injective position
  bound : ∀ k, position k < m
  exact : ∀ i, i < m → (accepted a i ↔ ∃ k, position k = i)

omit [NeZero p.x.d] in
theorem positions {I : Type} [Fintype I] {μ ν : Law I} {α spacing : ℝ}
    {f : I → Fin p.x.d → ℝ} (threshold : (num a "cutoff":ℝ) = α)
    (rule : ∀ i, 0 < ν.w i ↔ α ≤ μ.w i)
    (cloud : Holds a spacing μ f) : ∃ r : Ranks a (Fintype.card I) ν.Support, ∀ k (j : Fin p.x.d),
      (Cells.old a (r.position k) j.val:ℝ)*spacing = f k.val j := by
  classical
  obtain ⟨xs,z,all⟩ := cloud
  have onto : Function.Bijective xs.get :=
    ⟨fun i j h => z.nodup.get_inj_iff.mp h,fun k => List.mem_iff_get.mp (all k)⟩
  let e := Equiv.ofBijective xs.get onto
  have len := Fintype.card_congr e
  rw [Fintype.card_fin] at len
  let pos := fun k : ν.Support => (e.symm k.val).val
  refine ⟨⟨pos,?_,?_,?_⟩,?_⟩
  case refine_4 =>
    intro k j
    have h := (z.atRow _ (e (e.symm k.val)) (List.getElem?_eq_getElem (e.symm k.val).isLt)).2 j
    rw [e.apply_symm_apply] at h;exact h
  · intro i j h
    exact Subtype.ext (e.symm.injective (Fin.ext h))
  · intro i
    exact (e.symm i.val).isLt.trans_eq len
  intro i hi
  let j : Fin xs.length := ⟨i,by omega⟩
  have value := (z.atRow i (e j) (List.getElem?_eq_getElem j.isLt)).1
  unfold accepted
  rw [← Rat.cast_le (K:=ℝ),threshold,value,← rule]
  constructor
  · intro h
    refine ⟨⟨e j,h⟩,?_⟩
    change (e.symm (e j)).val = i
    rw [e.symm_apply_apply]
  · rintro ⟨k,hk⟩
    have eq : e.symm k.val = j := Fin.ext hk
    rw [← eq,e.apply_symm_apply]
    exact k.property

theorem trimmed (s : Last (p:=p) P w) (cut : (num a "cutoff":ℝ) = (plan P).ζ)
    (cloud : Holds a (plan P).h s.c.μ s.c.z) :
    ∃ r : Ranks a (Fintype.card s.c.A) (screenedGroup (p:=p) s).c.A,
      ∀ k (j : Fin p.x.d), (Cells.old a (r.position k) j.val:ℝ)*(plan P).h = (screenedGroup (p:=p) s).c.z k j := by
  have small : (Fintype.card s.c.A:ℝ) ≤ (plan P).d+1 := by
    change _ ≤ (Fintype.card (Fin p.x.d):ℝ)+1
    exact_mod_cast s.small
  unfold screenedGroup trim
  generalize (plan P).cutoff = bound
  rcases bound with ⟨hz,_,hc⟩
  let b := Machine.retain s.c.μ hz ((mul_le_mul_of_nonneg_right small hz.le).trans hc)
  exact positions (p:=p) cut b.property.1 cloud

namespace Ranks
open Finset
variable {I : Type} [Fintype I] {m : ℕ} (r : Ranks a m I)

def total (i : ℕ) := ∑ k, if r.position k < i then (1:ℕ) else 0

theorem first : r.total 0 = 0 := by simp [total]
theorem last : r.total m = Fintype.card I := by simp [total,r.bound]

theorem plus (i : ℕ) (k : I) (u : r.position k = i) :
    r.total (i+1) = r.total i + 1 := by
  classical
  have eq (j : I) : (if r.position j < i+1 then (1:ℕ) else 0) =
      (if r.position j < i then 1 else 0) + (if k = j then 1 else 0) := by
    by_cases h : k=j
    · subst j;simp [u]
    · have hn : r.position j ≠ i := fun e => h (r.inject (u.trans e.symm))
      split_ifs <;> omega
  simp [total,eq,sum_add_distrib]

theorem stay (i) (hi : i < m) (h : ¬ accepted a i) :
    r.total (i+1) = r.total i := by
  apply sum_congr rfl
  intro j _
  have neq : r.position j ≠ i := fun e => h ((r.exact i hi).mpr ⟨j,e⟩)
  split_ifs <;> omega

end Ranks
end FixedPoint.Online.Proof.Walk
