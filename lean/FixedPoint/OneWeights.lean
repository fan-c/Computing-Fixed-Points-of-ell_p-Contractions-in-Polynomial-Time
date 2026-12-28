import FixedPoint.WalkBounds

/-! The large dyadic mesh can be represented by runs of integer exponents.
Any history of n updates has at most 2n change points per coordinate. -/
noncomputable section
open Finset
namespace FixedPoint.One

variable {J : Type} [Fintype J] [DecidableEq J] {m : ℕ} [NeZero m]
  {f : Map J} {τ : ℝ} {p : J → Law (Fin m)}

def agree (s : Finset ℕ) (i k : Fin m) :=
  ∀ x ∈ s, (x ≤ i.val ↔ x ≤ k.val)

theorem Round.cuts (b : Round f p τ) (j : J) :
    ∃ s : Finset ℕ, s.card ≤ 2 ∧ ∀ i k : Fin m, agree s i k → (b.hit j i ↔ b.hit j k) := by
  classical
  let h := univ.filter (b.hit j)
  by_cases he : h.Nonempty
  · obtain ⟨u,hu,lo⟩ := exists_min_image h Fin.val he
    obtain ⟨v,hv,hi⟩ := exists_max_image h Fin.val he
    have eq (i : Fin m) : b.hit j i ↔ u.val ≤ i.val ∧ i.val ≤ v.val := by
      constructor
      · intro e
        have hm : i ∈ h := mem_filter.mpr ⟨mem_univ _,e⟩
        exact ⟨lo i hm,hi i hm⟩
      · rintro ⟨hl,hr⟩
        have hp : 0 ≤ (m:ℝ) := Nat.cast_nonneg _
        exact ⟨(mem_filter.mp hu).2.1.trans (div_le_div_of_nonneg_right (by exact_mod_cast hl) hp),
          (div_le_div_of_nonneg_right (add_le_add (Nat.cast_le.mpr hr) le_rfl) hp).trans
            (mem_filter.mp hv).2.2⟩
    refine ⟨{u.val,v.val+1},by simpa using card_insert_le u.val {v.val+1},?_⟩
    intro i k a
    rw [eq,eq,a _ (mem_insert_self _ _)]
    have := a (v.val+1) (by simp)
    omega
  · refine ⟨∅,by simp,?_⟩
    have hn (i) : ¬b.hit j i := fun e => he ⟨i,mem_filter.mpr ⟨mem_univ _,e⟩⟩
    intro i k _
    simp [hn]

def Runs (p : Law (Fin m)) (n : ℕ) :=
  ∃ (s : Finset ℕ) (a : ℝ) (e : Fin m → ℕ), s.card ≤ 2*n ∧ 0 < a ∧
    (∀ i, e i ≤ n) ∧ (∀ i, p.w i = a*(Real.exp 1)^e i) ∧ ∀ i k, agree s i k → e i = e k

theorem uniform_runs (m : ℕ) [NeZero m] : Runs (uniform m) 0 :=
  ⟨∅,1/m,fun _ => 0,by simp,div_pos zero_lt_one (by exact_mod_cast NeZero.pos m),fun _ => le_rfl,by simp [uniform],by simp⟩

theorem Round.compress (b : Round f p τ) {n : ℕ} (j : J) (h : Runs (p j) n) :
    Runs (b.update j) (n+1) := by
  classical
  obtain ⟨s,a,e,hs,ha,he,hw,hc⟩ := h
  obtain ⟨t,ht,hg⟩ := b.cuts j
  have hq : 0 ≤ b.q j := (p j).ge (fun _ => flag_nonneg _)
  have := boost_pos
  refine ⟨s ∪ t,a/(1+boost*b.q j),fun i => e i + if b.hit j i then 1 else 0,
    (card_union_le _ _).trans (by omega),by positivity,?_,?_,?_⟩
  · intro i
    dsimp only
    have := he i
    split <;> omega
  · intro i
    rw [b.exp_weight,hw,pow_add]
    by_cases h : b.hit j i
    · rw [if_pos h,flag_yes h];ring
    · rw [if_neg h,flag_no h,Real.exp_zero];ring
  · intro i k h
    dsimp only
    rw [hc i k (fun _ hx => h _ (mem_union_left _ hx)),
      if_congr (hg i k (fun _ hx => h _ (mem_union_right _ hx))) rfl rfl]

inductive History (f : Map J) (τ : ℝ) : ℕ → (J → Law (Fin m)) → Prop where
  | start : History f τ 0 (fun _ => uniform m)
  | step {n p} (prev : History f τ n p) (b : Round f p τ) (fail : b.fail) :
    History f τ (n+1) b.update

theorem History.compressed {n : ℕ} (h : History f τ n p) (j : J) : Runs (p j) n := by
  induction h with
  | start => exact uniform_runs _
  | step _ b _ ih => exact b.compress j ih

end FixedPoint.One
