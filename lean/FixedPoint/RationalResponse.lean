import FixedPoint.RationalBox

noncomputable section
open Finset Real
namespace FixedPoint.RatGame.View
open EAH
open Draft (Shape)
variable {J : Type} [Fintype J] [Nonempty J] [DecidableEq J]
  {P : Data J} (s : Scale (P.p-1) P.z) {b : State J} (w : View b)

def T := (Fintype.card J:ℝ)*((s.N-1:ℕ):ℝ)
def margin := 1/(12*Fintype.card J*T s)
def Enough := 16*s.ρ^P.p ≤ 1/(12*Fintype.card J*((Fintype.card J:ℝ)*s.N))

omit [DecidableEq J] in
theorem posT : 0 < T s := by
  have e : 0 < s.N-1 := Nat.sub_pos_of_lt s.many
  unfold T;positivity

omit [DecidableEq J] in
theorem enough_margin (a : Enough s) : 16*s.ρ^P.p ≤ margin s := by
  have h := posT s
  apply le_trans a
  apply one_div_le_one_div_of_le (by positivity)
  unfold T
  gcongr
  exact Nat.sub_le _ _

def interior (i : Fin (s.N-1)) : Fin s.N := ⟨i.val+1,by omega⟩

def cube (k : J → Fin s.N) : Cell J s.Edge :=
  ⟨fun j => (k j).castSucc,fun j => (k j).succ⟩

omit [DecidableEq J] [Nonempty J] in
theorem proper (k : J → Fin s.N) : (cube s k).Proper (w.v s) :=
  fun j => (s.uniform (w.valid j) (k j)).1

def table (x : Key s → ℝ) (l : Hyp J) := w.value s (fun i => x (l,i))

def combine (x : Key s → ℝ) (hx : (w.box s).inside x)
    (z : Hyp J → J → s.Edge → ℝ) (hz : z = w.table s x) :
    {θ : Law (Hyp J) // ∀ j (i : Fin s.N), 0 < i.val →
      margin s * w.alpha s j i.castSucc ≤ |pool θ z j i.castSucc|} := by
  let ξ := fun i : J × Fin (s.N-1) => fun l => z l i.1 (interior s i.2).castSucc
  have hc : (Fintype.card (J × Fin (s.N-1)):ℝ) ≤ T s := by simp [T]
  let y := Flip.distribution (posT s) hc ξ (fun i => w.alpha s i.1 (interior s i.2).castSucc)
    (fun i => by unfold ξ;rw [hz];exact w.large s x hx _ _)
  refine ⟨y.val,fun j i hi => ?_⟩
  have d : (6:ℝ) * Fintype.card (Hyp J) * T s = 12 * Fintype.card J * T s := by
    rw [Fintype.card_prod,Fintype.card_bool,Nat.cast_mul,Nat.cast_ofNat];ring
  rw [margin,← d]
  let k : Fin (s.N-1) := ⟨i.val-1,by omega⟩
  have e : interior s k = i := Fin.ext (Nat.sub_add_cancel hi)
  have a := y.property (j,k)
  unfold ξ at a
  dsimp only at a
  rw [e] at a
  exact a

def cross {n : ℕ} (p : Fin (n+1) → Prop) [DecidablePred p]
    (a : p 0) (z : ¬p (Fin.last n)) :
    {i : Fin n // p i.castSucc ∧ ¬p i.succ} :=
  by
  let f := univ.filter (fun i : Fin n => p i.castSucc ∧ ¬p i.succ)
  have ok : ∃ i : Fin n, p i.castSucc ∧ ¬p i.succ := by
    by_contra! no
    apply z
    have h (i : Fin (n+1)) : p i := by
      induction i using Fin.induction with
      | zero => exact a
      | succ i ih => exact no i ih
    exact h _
  have ne : f.Nonempty := by
    obtain ⟨i,hi⟩ := ok
    exact ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  exact ⟨f.min' ne,(mem_filter.mp (f.min'_mem ne)).2⟩

abbrev Witness (k : J → Fin s.N) := Boundary P (w.v s) (cube s k)

def choose (budget : Enough s) (x : Key s → ℝ) (hx : (w.box s).inside x)
    (z : Hyp J → J → s.Edge → ℝ) (hz : z = w.table s x) :
    {k : J → Fin s.N // ∀ t : w.Witness s k, ∃ l,
      pairing t.c (z l) + 8 * D t.c (w.mean s) ≤ 0} := by
  classical
  let y := w.combine s x hx z hz
  let p := fun j e => w.v s j e = 0 ∨ (w.v s j e ≠ 1 ∧ 0 < pool y.val z j e)
  let k := fun j => cross (p j) (Or.inl (s.ends (w.valid j)).1)
    (by simp [p,v,(s.ends (w.valid j)).2])
  let u := fun j => (k j).val
  refine ⟨u,fun t => ?_⟩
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
  apply outer_response y.val z _ _ _
  · apply inward_of_signs (cube s u) _ _ t.signs
    · intro j nz
      exact ((k j).property.1.resolve_left (fun h => nz (t.ends j _ (Or.inl h)))).2.le
    · intro j nz
      by_contra! hp
      exact (k j).property.2 (.inr ⟨fun h => nz (t.ends j _ (Or.inr h)),hp⟩)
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
      apply le_trans _ (y.property j i hi)
      linarith [w.mean_bound s j i.castSucc]
    · rw [if_pos (.inr (Nat.eq_zero_of_not_pos hi))]
      simp

structure Move where
  label : Hyp J
  index : J → Fin s.N
  info : w.Witness s index

def slope (c : J → s.Edge → ℝ) (j : J) (a : s.Mark) (i : s.shape.Key) :=
  ∑ e, if w.tag s j e = a then c j e*w.φ s j e i else 0

def rows : Rows (Key s) (w.Move s) where
  c t := 8*D t.info.c (w.mean s)
  g t i := if t.label = i.1 then w.slope s t.info.c i.2.1 i.2.2.1 i.2.2.2 else 0
  bounded t i := by
    split
    · apply le_trans (abs_sum_le_sum_abs _ _)
      refine (sum_le_sum (g := fun e => |t.info.c i.2.1 e|) fun e _ => ?_).trans
        ((t.info.mass i.2.1).trans (by norm_num))
      split
      · rw [abs_mul];exact mul_le_of_le_one_right (abs_nonneg _) (s.shape.entryI _ _ _)
      · simp
    · norm_num

omit [DecidableEq J] [Nonempty J] in
theorem along (c : J → s.Edge → ℝ) (j : J) (q : Coord s → ℝ) :
    (∑ a, ∑ i, w.slope s c j a i * q (j,a,i)) =
    ∑ e, c j e * w.value s q j e := by
  unfold slope
  simp only [sum_mul,ite_mul,zero_mul]
  rw [sum_congr rfl (fun a _ => sum_comm (s := univ) (t := univ)
    (f := fun i e => if w.tag s j e = a then c j e*w.φ s j e i*q (j,a,i) else 0))]
  rw [sum_comm]
  apply sum_congr rfl
  intro e _
  rw [sum_eq_single (w.tag s j e)]
  · simp only [if_true,mul_assoc,← mul_sum,value,Shape.dot]
  · intro a _ h
    simp [h.symm]
  · simp

omit [Nonempty J] in
theorem utility (t : w.Move s) (q : Key s → ℝ) :
    (w.rows s).u t q = pairing t.info.c (w.table s q t.label) + 8*D t.info.c (w.mean s) := by
  rw [Rows.u,Fintype.sum_prod_type,sum_eq_single t.label]
  · rw [add_comm]
    apply congrArg (· + 8 * D t.info.c (w.mean s))
    simp only [rows,if_true,Fintype.sum_prod_type,pairing]
    apply sum_congr rfl
    intro j _
    simpa only [Fintype.sum_prod_type] using w.along s t.info.c j (fun i => q (t.label,i))
  · intro l _ h
    simp [rows,h.symm]
  · simp

def answer (budget : Enough s) (O : Engine) :
    Forward.Answer (Inner.steps s.shape) (1+Inner.steps s.shape) (Inner.steps s.shape) 0
      (max (Inner.dim s.shape) (dim s)) (max (Inner.steps s.shape) (steps s))
      (w.box s) (w.rows s) 0 (Success P) := by
  intro x hx
  let z := w.table s x
  let k := w.choose s budget x hx z rfl
  let run := Inner.play s.shape (w.v s) (fun j => s.inside (w.valid j)) (cube s k.val)
    (w.proper s k.val) O
  refine (run.resize rfl rfl rfl rfl (le_max_left _ _) (le_max_left _ _)).map ?_
  rintro (h|t)
  · exact .inl h
  let cost := fun l => pairing t.c (z l)
  let a := (Scan.minimum cost).val
  have score : cost a + 8*D t.c (w.mean s) ≤ 0 := by
    obtain ⟨l,hl⟩ := k.property t
    exact (add_le_add ((Scan.minimum_spec cost).1 l) le_rfl).trans hl
  refine .inr ⟨⟨a,k.val,t⟩,?_⟩
  rw [utility]
  exact score

abbrev Played := Certificate (w.box s) (w.rows s) P.fee (steps s)
def play (budget : Enough s) (O : Engine) :
    Paid (steps s * Inner.steps s.shape)
      (steps s*(1+Inner.steps s.shape)+(1+steps s))
      (steps s * Inner.steps s.shape) (steps s)
      (max (Inner.dim s.shape) (dim s)) (max (Inner.steps s.shape) (steps s))
      (Success P ⊕ w.Played s) := by
  classical
  let run := O.play .coarse (fun i => (w.limits s i.1 i.2).2.1)
    (w.answer s budget O) (le_max_right _ _) (le_max_right _ _)
    P.fp P.fs (fun i => ⟨(w.limits s i.1 i.2).1,(w.limits s i.1 i.2).2.2⟩)
  exact run.resize rfl rfl (by simp only [Level.inner,Nat.add_zero];rfl)
    (by simp only [Level.outer,Nat.zero_add,Nat.mul_one];rfl) le_rfl le_rfl

end FixedPoint.RatGame.View
