import FixedPoint.Pieces

/-! The physical order makes the first closed interval scan agree
with the loop that tests only upper ends, including every tie. -/
noncomputable section
namespace FixedPoint.Draft.Shape
variable {r ζ : ℝ} (s : Shape r ζ) (C : Span)

theorem orderedRadii {i j : Fin (s.k+1)} (h : s.halfAddress i < s.halfAddress j) :
    s.out C i ≤ s.inn C j := by
  have hi := i.isLt
  have hj := j.isLt
  unfold halfAddress at h
  have pos : j.val ≠ 0 := by intro z;rw [if_pos z] at h;omega
  rw [if_neg pos] at h
  have hr := s.hr
  have hq : 1 ≤ 1 + 1/(4*(r+1)) := le_add_of_nonneg_right (by positivity)
  have ht : 0 ≤ μ C := (half_pos (sub_pos.mpr C.lt)).le
  have anti (m n : ℕ) (le : n ≤ m) : rad C r m ≤ rad C r n :=
    div_le_div_of_nonneg_left ht (by positivity) (pow_le_pow_right₀ hq le)
  unfold inn out
  rw [if_neg pos]
  split
  · exact anti _ _ (by omega)
  · rename_i nz
    rw [if_neg nz] at h
    exact anti _ _ (by omega)

theorem earlier {i j : s.Tag} (h : (s.address i).val < (s.address j).val) :
    s.b C i ≤ s.a C j := by
  have u (l : Fin (s.k+1)) : s.halfAddress l ≤ s.k := by
    unfold halfAddress
    split <;> omega
  have e := u i.2
  have f := u j.2
  have l := (s.ends C i.2).2.2.1
  have g := (s.ends C j.2).2.2.1
  unfold μ at l g
  unfold address at h
  unfold a b
  by_cases left : i.1 = true <;> by_cases right : j.1 = true <;>
    simp only [left,right,Bool.false_eq_true,if_true,if_false] at h ⊢
  · exact sub_le_sub_left (s.orderedRadii C (i:=j.2) (j:=i.2) (by omega)) _
  · omega
  · linarith
  · exact add_le_add_left (s.orderedRadii C h) _

theorem firstIndex {A : Type} (f : A → ℕ) (p : A → Prop) [DecidablePred p]
    (l : List A) (h : ∃ i ∈ l, p i) (ord : l.Pairwise (fun i j => f i < f j)) :
    ∀ j ∈ l, p j → f (Scan.firstOn p l h).val ≤ f j := by
  induction l with
  | nil => simp at h
  | cons i l ih =>
    obtain ⟨low,tail⟩ := List.pairwise_cons.mp ord
    intro j mem ok
    rw [Scan.firstOn]
    split
    · rcases List.mem_cons.mp mem with rfl|mem
      · exact le_rfl
      · exact (low _ mem).le
    · rename_i no
      rcases List.mem_cons.mp mem with rfl|mem
      · exact (no ok).elim
      · exact ih _ tail _ mem ok

theorem firstBand (x : ℝ) (hx : C.mem x) (j : s.Tag) :
    s.b C j < x ↔ (s.address j).val < (s.address (s.locate C x hx).val).val := by
  let a := s.locate C x hx
  have low (k : s.Tag) (u : s.a C k ≤ x ∧ x ≤ s.b C k) :
      (s.address a.val).val ≤ (s.address k).val := by
    have order : s.bands.Pairwise (fun i j => (s.address i).val < (s.address j).val) := by
      apply List.pairwise_ofFn.mpr
      intro i j lt
      change (s.physical (s.physical.symm i)).val < (s.physical (s.physical.symm j)).val
      simpa only [Equiv.apply_symm_apply] using lt
    exact firstIndex (fun i => (s.address i).val) _ _ _ order k (s.bands_mem k) u
  have good := (s.geometry C j).2.1
  constructor
  · intro h
    rcases lt_trichotomy (s.address j).val (s.address a.val).val with h'|h'|h'
    · exact h'
    · have e := s.address_injective (Fin.ext h')
      exact (h.not_ge (e.symm ▸ a.property.2)).elim
    · exact (h.not_ge (a.property.2.trans ((s.earlier C h').trans good.le))).elim
  · intro h
    exact lt_of_not_ge fun g => h.not_ge (low j ⟨good.le.trans ((s.earlier C h).trans a.property.1),g⟩)

end FixedPoint.Draft.Shape
