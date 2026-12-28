import FixedPoint.FlipArithmetic
import FixedPoint.Responses

/-! Fixed finite scans and a bounded implementation of the sign flips.
The order is the array order chosen for each finite type. -/
noncomputable section
open Finset
namespace FixedPoint
namespace Scan
variable {A : Type}

def firstOn (p : A → Prop) [DecidablePred p] :
    (l : List A) → (∃ i ∈ l, p i) → {i // p i}
  | [], h => False.elim (by simp at h)
  | a :: l, h =>
    if ha : p a then ⟨a,ha⟩ else firstOn p l (by
      obtain ⟨i,hi,hp⟩ := h
      rcases List.mem_cons.mp hi with rfl|hi
      · exact (ha hp).elim
      · exact ⟨i,hi,hp⟩)

def first [Fintype A] (p : A → Prop) [DecidablePred p] (h : ∃ i, p i) : {i // p i} :=
  firstOn p univ.toList (by simpa using h)

end Scan
namespace Bang
variable {H L : Type} [Fintype H] [Fintype L] [DecidableEq L]

def spins (T : ℝ) (ξ : L → H → ℝ) : (n : ℕ) →
    {χ : L → Bool // (∀ i, ¬Eligible T ξ χ i) ∨ (n:ℝ)*(4/3) ≤ energy (W T ξ χ)}
  | 0 => ⟨fun _ => true,Or.inr (by
      rw [Nat.cast_zero,zero_mul];exact sum_nonneg fun _ _ => sq_nonneg _)⟩
  | n+1 => by
    classical
    let z := spins T ξ n
    let tests := (ScanCost.flags T ξ z.val).val
    by_cases h : ∃ i, tests i = true
    · let i := Scan.first (fun i => tests i = true) h
      have hi := (ScanCost.test T ξ z.val i.val).mp i.property
      have h₀ := z.property.resolve_left (fun no => no i.val hi)
      refine ⟨flip z.val i.val,Or.inr ?_⟩
      rw [Nat.cast_succ]
      linarith [flip_gain hi]
    · exact ⟨z.val,Or.inl (fun i ok => h ⟨i,(ScanCost.test T ξ z.val i).mpr ok⟩)⟩

def flipBudget (l : ℕ) (T : ℝ) := ⌊12*l*T^2⌋₊ + 1

def signs {T : ℝ} (hc : (Fintype.card L:ℝ) ≤ T) (ξ : L → H → ℝ) :
    {χ : L → Bool // ∀ e, ¬Eligible T ξ χ e} := by
  let z := spins T ξ (flipBudget (Fintype.card H) T)
  refine ⟨z.val,z.property.resolve_right ?_⟩
  intro he
  have upper := energy_upper hc ξ z.val
  have h := Nat.lt_floor_add_one (12*(Fintype.card H:ℝ)*T^2)
  unfold flipBudget at he
  push_cast at he
  linarith

def distribution [Nonempty H] {T : ℝ} (hT : 0 < T) (hc : (Fintype.card L : ℝ) ≤ T)
    (ξ : L → H → ℝ) (α : L → ℝ) (large : ∀ e, ∃ h, α e ≤ |ξ e h|) :
    {θ : Law H // ∀ e, (1 / (6 * Fintype.card H * T)) * α e ≤ |θ.avg (ξ e)|} := by
  let s := signs hc ξ
  let χ := s.val
  have hχ : ∀ e, ¬Eligible T ξ χ e := s.property
  let z := ∑ h, W T ξ χ h
  have hz : 0 < z := sum_pos (fun h _ => by linarith [(W_bounds hc ξ χ h).1]) univ_nonempty
  have hz' : z ≤ (Fintype.card H : ℝ) * (4*T) :=
    (sum_le_sum (s := univ) fun h _ => (W_bounds hc ξ χ h).2).trans_eq (by simp)
  let θ : Law H := ⟨fun h => W T ξ χ h / z, fun h =>
    div_nonneg (by linarith [(W_bounds hc ξ χ h).1]) hz.le,
    by rw [← sum_div]; exact div_self hz.ne'⟩
  refine ⟨θ, fun e => ?_⟩
  obtain ⟨h, hh⟩ := large e
  have han := hh.trans (component (ξ e) h)
  have hd : 0 < (Fintype.card H : ℝ) := by exact_mod_cast Fintype.card_pos
  by_cases ha : 0 < α e
  · have pn := ha.trans_le han
    have hpr : 2/3 < |proj (W T ξ χ) (ξ e)| :=
      lt_of_not_ge fun hb => hχ e ⟨pn, hb⟩
    have hid : θ.avg (ξ e) = norm₂ (ξ e) * proj (W T ξ χ) (ξ e) / z := by
      simp only [θ, Law.avg, proj, unitVec, mul_sum, sum_div]
      apply sum_congr rfl
      intro i _
      field_simp
    rw [hid, abs_div, abs_of_pos hz, abs_mul, abs_of_pos pn,
      one_div, inv_mul_eq_div, div_le_div_iff₀ (by positivity) hz]
    have le := mul_le_mul han hz' hz.le pn.le
    nlinarith [mul_lt_mul_of_pos_right hpr
      (show 0 < norm₂ (ξ e) * (6 * Fintype.card H * T) by positivity)]
  · exact le_trans (mul_nonpos_of_nonneg_of_nonpos (by positivity) (le_of_not_gt ha))
      (abs_nonneg _)


end Bang

variable {J A E : Type} [Fintype J] [Nonempty J] [Fintype A] [Fintype E]
  {P : Problem J} {a : Atoms J A} {w : J → Law A} {g : Grid P a w E}

def Grid.distribute (g : Grid P a w E) [DecidableEq J] [DecidableEq E]
    (hc : (Fintype.card g.Active:ℝ) ≤ g.T) (q : ∀ l, g.Guess l)
    (values : Hyp J → J → E → ℝ) (hv : values = fun l => g.read (q l).val) :
    {θ : Law (Hyp J) // ∀ j e, g.margin * g.α j e ≤
      |pool θ (fun l => g.read (q l).val) j e|} := by
  let ξ := fun i : g.Active => fun l : Hyp J => values l i.val.1 i.val.2
  let z := Bang.distribution g.hT hc ξ (fun i => g.α i.val.1 i.val.2)
    (fun i => by unfold ξ;rw [hv];exact g.large q _ _ i.property)
  refine ⟨z.val, fun j e => ?_⟩
  by_cases h : 0 < g.α j e
  · have hc' : (6:ℝ) * Fintype.card (Hyp J) * g.T = 12 * Fintype.card J * g.T := by
      rw [Fintype.card_prod, Fintype.card_bool, Nat.cast_mul, Nat.cast_ofNat]; ring
    have hn := z.property ⟨(j,e),h⟩
    rw [Grid.margin,← hc']
    rw [← hv]
    exact hn
  · have hz := le_antisymm (le_of_not_gt h) (g.α_nonneg j e)
    rw [hz,mul_zero]
    exact abs_nonneg _


variable [DecidableEq J] [DecidableEq E]

def crossing (g : Grid P a w E) (ax : Axes g)
    (hc : (Fintype.card g.Active:ℝ) ≤ g.T) (q : ∀ l, g.Guess l)
    (values : Hyp J → J → E → ℝ) (hv : values = fun l => g.read (q l).val) :
    {k : J → ℕ // (∀ j, k j < ax.n j) ∧ (ax.box k).Proper g.v ∧
      ∀ c : J → E → ℝ,
      (∀ j, c j ((ax.box k).lo j) ≤ 0 ∧ 0 ≤ c j ((ax.box k).hi j) ∧
        ∀ e, e ≠ (ax.box k).lo j → e ≠ (ax.box k).hi j → c j e = 0) →
      (∀ j e, g.v j e = 0 ∨ g.v j e = 1 → c j e = 0) →
      ∃ l, pairing c (g.read (q l).val) + g.margin * D c g.α ≤ 0} := by
  classical
  let z := g.distribute hc q values hv
  let θ := z.val
  have hθ := z.property
  let bar := pool θ values
  let pos := fun j e => g.v j e = 0 ∨ (g.v j e ≠ 1 ∧ 0 ≤ bar j e)
  have h : ∀ j, ∃ k < ax.n j, pos j (ax.atIndex j k) ∧ ¬pos j (ax.atIndex j (k+1)) := by
    intro j
    apply first_crossing (fun i => pos j (ax.atIndex j i)) (Or.inl (ax.start j))
    simp [pos, ax.finish j]
  let pick (j : J) := Scan.first (fun i : Fin (ax.n j) =>
    pos j (ax.atIndex j i.val) ∧ ¬pos j (ax.atIndex j (i.val+1))) (by
      obtain ⟨i,hi,hp⟩ := h j
      exact ⟨⟨i,hi⟩,hp⟩)
  let k := fun j => (pick j).val.val
  have hk (j : J) : k j < ax.n j := (pick j).val.isLt
  have cross (j : J) : pos j (ax.atIndex j (k j)) ∧ ¬pos j (ax.atIndex j (k j+1)) :=
    (pick j).property
  refine ⟨k, hk, fun j => ax.inc j _ (hk j), fun c signs zero => ?_⟩
  apply outer_response θ _ c _ _ _ hθ
  rw [← hv]
  apply inward_of_signs (ax.box k) _ _ signs
  · intro j nz
    exact ((cross j).1.resolve_left (fun h => nz (zero j _ (Or.inl h)))).2
  · intro j nz
    by_contra! hq
    have hn : g.v j ((ax.box k).hi j) ≠ 1 := fun h => nz (zero j _ (Or.inr h))
    exact (cross j).2 (Or.inr ⟨hn,hq.le⟩)

end FixedPoint
