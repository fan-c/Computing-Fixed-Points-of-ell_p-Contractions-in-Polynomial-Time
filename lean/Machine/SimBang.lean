import Machine.SimTrial

/-! Treat every legal flip and every first crossing, independent of the
enumeration chosen by an abstract Fintype. -/
noncomputable section
open Finset Real
namespace FixedPoint.Online.Proof.Games
open RatGame EAH Dialog
namespace Bang
open RatGame.Flip
variable {H L : Type} [Fintype H] [Nonempty H] [Fintype L]

def weights (T : ℝ) (ξ : L → H → ℝ) (χ : L → Bool) (h : H) :=
  W T ξ χ h / ∑ i, W T ξ χ i

theorem distribution {T : ℝ} (hT : 0 < T) (hc : (Fintype.card L : ℝ) ≤ T)
    (ξ : L → H → ℝ) (α : L → ℝ) (large : ∀ e, ∃ h, α e ≤ |ξ e h|)
    (χ : L → Bool) (hχ : ∀ e, ¬Eligible T ξ χ e) :
    ∃ θ : Law H, θ.w = weights T ξ χ ∧ ∀ e, (1 / (6 * Fintype.card H * T)) * α e ≤ |θ.avg (ξ e)| := by
  let z := ∑ h, W T ξ χ h
  have hz : 0 < z := sum_pos (fun h _ => by linarith [(W_bounds hc ξ χ h).1]) univ_nonempty
  have hz' : z ≤ (Fintype.card H : ℝ) * (4*T) :=
    (sum_le_sum (s := univ) fun h _ => (W_bounds hc ξ χ h).2).trans_eq (by simp)
  let θ : Law H := ⟨fun h => W T ξ χ h / z, fun h =>
    div_nonneg (by linarith [(W_bounds hc ξ χ h).1]) hz.le,
    by rw [← sum_div]; exact div_self hz.ne'⟩
  refine ⟨θ,rfl,fun e => ?_⟩
  obtain ⟨h, hh⟩ := large e
  have han := hh.trans (component (ξ e) h)
  have hd : 0 < (Fintype.card H : ℝ) := by exact_mod_cast Fintype.card_pos
  by_cases ha : 0 < α e
  · have pn := ha.trans_le han
    have hpr : 2/3 < |proj (W T ξ χ) (ξ e)| :=
      lt_of_not_ge fun hb => hχ e ⟨pn, hb⟩
    have hid : θ.avg (ξ e) = Flip.norm (ξ e) * proj (W T ξ χ) (ξ e) / z := by
      simp only [θ, Law.avg, proj, unitVec, mul_sum, sum_div]
      apply sum_congr rfl
      intro i _
      field_simp
    rw [hid, abs_div, abs_of_pos hz, abs_mul, abs_of_pos pn,
      one_div, inv_mul_eq_div, div_le_div_iff₀ (by positivity) hz]
    have le := mul_le_mul han hz' hz.le pn.le
    nlinarith [mul_lt_mul_of_pos_right hpr
      (show 0 < Flip.norm (ξ e) * (6 * Fintype.card H * T) by positivity)]
  · exact le_trans (mul_nonpos_of_nonneg_of_nonpos (by positivity) (le_of_not_gt ha))
      (abs_nonneg _)

end Bang

variable {J : Type} [Fintype J] [Nonempty J] [DecidableEq J] {P : Data J}
  {s : Scale (P.p-1) P.z} {b : FixedPoint.State J} (w : View b)
open RatGame.View
abbrev Interior (s : Scale (P.p-1) P.z) := J × Fin (s.N-1)
def xi (s : Scale (P.p-1) P.z) (q : View.Key s → ℝ) (i : Interior s) (l : Hyp J) :=
  w.table s q l i.1 (interior s i.2).castSucc

omit [DecidableEq J] [Nonempty J] in
theorem interior_size (s : Scale (P.p-1) P.z) :
    (Fintype.card (Interior s):ℝ) ≤ T s := by simp [Interior,T]

def mixture (s : Scale (P.p-1) P.z) (q : View.Key s → ℝ) (χ : Interior s → Bool) :=
  Bang.weights (T s) (xi w s q) χ

theorem normalized (q : View.Key s → ℝ) (hq : (w.box s).inside q)
    (χ : Interior s → Bool) (hχ : ∀ e, ¬ Flip.Eligible (T s) (xi w s q) χ e) :
    ∃ θ : Law (Hyp J), θ.w = mixture w s q χ ∧ ∀ j (i : Fin s.N), 0 < i.val →
      margin s * w.alpha s j i.castSucc ≤ |pool θ (w.table s q) j i.castSucc| := by
  obtain ⟨θ,id,y⟩ := Bang.distribution (posT s) (interior_size s) (xi w s q)
    (fun i => w.alpha s i.1 (interior s i.2).castSucc)
    (fun _ => w.large s q hq _ _) χ hχ
  refine ⟨θ,id,fun j i hi => ?_⟩
  have d : (6:ℝ) * Fintype.card (Hyp J) * T s = 12 * Fintype.card J * T s := by
    rw [Fintype.card_prod,Fintype.card_bool,Nat.cast_mul,Nat.cast_ofNat];ring
  rw [margin,← d]
  let k : Fin (s.N-1) := ⟨i.val-1,by omega⟩
  have e : interior s k = i := Fin.ext (Nat.sub_add_cancel hi)
  have a := y (j,k)
  unfold xi at a
  dsimp only at a
  rw [e] at a
  exact a

def pooled (s : Scale (P.p-1) P.z) (q : View.Key s → ℝ)
    (χ : Interior s → Bool) (j : J) (e : s.Edge) :=
  ∑ l, mixture w s q χ l * w.table s q l j e

def signChange (s : Scale (P.p-1) P.z) (q : View.Key s → ℝ)
    (χ : Interior s → Bool) (k : J → Fin s.N) :=
  ∀ j, (w.v s j (k j).castSucc = 0 ∨ 0 < pooled w s q χ j (k j).castSucc) ∧
    (w.v s j (k j).succ = 1 ∨ pooled w s q χ j (k j).succ ≤ 0)

theorem crossing (budget : Enough s) (q : View.Key s → ℝ) (hq : (w.box s).inside q)
    (χ : Interior s → Bool) (hχ : ∀ e, ¬ Flip.Eligible (T s) (xi w s q) χ e)
    (u : J → Fin s.N) (scan : signChange w s q χ u) : crosses w u q := by
  obtain ⟨θ,idθ,y⟩ := normalized w q hq χ hχ
  have val (j e) : pool θ (w.table s q) j e = pooled w s q χ j e := by
    simp only [pool,Law.avg,idθ,pooled]
  intro t
  let bar := fun j (e : s.Edge) => if e = Fin.last s.N ∨ e.val = 0 then 0 else w.mean s j e
  have id : D t.c (w.mean s) = D t.c bar := by
    apply sum_congr rfl
    intro j _
    apply sum_congr rfl
    intro e _
    by_cases he : e = Fin.last s.N
    · have v1 : w.v s j e = 1 := he.symm ▸ (s.ends (w.valid j)).2
      rw [t.ends j e (Or.inr v1),abs_zero,zero_mul,zero_mul]
    · by_cases hu : e.val = 0
      · have v0 : w.v s j e = 0 := by rw [show e = 0 from Fin.ext hu];exact (s.ends (w.valid j)).1
        rw [t.ends j e (Or.inl v0),abs_zero,zero_mul,zero_mul]
      · unfold bar;rw [if_neg (not_or.mpr ⟨he,hu⟩)]
  rw [id]
  apply outer_response θ (w.table s q) _ _ _
  · apply inward_of_signs (View.cube s u) _ _ t.signs
    · intro j nz
      rw [val]
      exact ((scan j).1.resolve_left (fun h => nz (t.ends j _ (Or.inl h)))).le
    · intro j nz
      rw [val]
      exact (scan j).2.resolve_left (fun h => nz (t.ends j _ (Or.inr h)))
  intro j e
  cases e using Fin.lastCases with
  | last => simp [bar]
  | cast i =>
    have v : i.castSucc ≠ Fin.last s.N := by
      intro e; exact i.isLt.ne (congrArg Fin.val e)
    unfold bar
    rw [show i.castSucc.val = i.val from rfl]
    by_cases hi : 0 < i.val
    · rw [if_neg (not_or.mpr ⟨v,hi.ne'⟩)]
      have q : 0 ≤ w.alpha s j i.castSucc := (w.range_scale s _ _).1
      have h := mul_le_mul_of_nonneg_right (enough_margin s budget) q
      apply le_trans _ (y j i hi)
      linarith [w.mean_bound s j i.castSucc]
    · rw [if_pos (.inr (Nat.eq_zero_of_not_pos hi))]
      simp

end FixedPoint.Online.Proof.Games
