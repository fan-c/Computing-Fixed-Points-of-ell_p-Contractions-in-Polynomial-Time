import FixedPoint.RationalInner

noncomputable section
open Finset Real
namespace FixedPoint.RatGame

open Draft (Shape Span layers coarseCount layer_count partition)
structure Scale (r ζ : ℝ) where
  shape : Shape r ζ
  N : ℕ
  pos : 0 < N
  many : 1 < N
  ρ : ℝ
  small : 0 < ρ
  half : ρ ≤ 1/2
  t : ℝ
  ht : 0 < t
  le : t ≤ 1
  m : ℕ
  dyadic : t = (1/2:ℝ)^m
  tiny : t^r ≤ ζ/2

namespace Scale
variable {r ζ : ℝ} (s : Scale r ζ)

abbrev Mark := Fin ⌈1/s.ρ⌉₊ ⊕ Option (Bool × Fin (layers s.t s.ρ+1))
abbrev Edge := Fin (s.N+1)
instance mark_ne : Nonempty s.Mark := ⟨Sum.inr none⟩

theorem budget : Fintype.card s.Mark ≤ coarseCount (s.t^r) r s.ρ := by
  have h := layer_count s.ht s.le s.shape.hr s.small s.half
  simp only [Mark,Fintype.card_sum,Fintype.card_option,Fintype.card_prod,Fintype.card_bool,
    Fintype.card_fin]
  omega

variable {J : Type} {b : State J} {j : J} {p : Profile} (m : p.Models b j)

def median (m : p.Models b j) := m.median.val

def raw (m : p.Models b j) : s.Mark → ℝ
  | .inl i => (m.quantile (i.val*s.ρ) (mul_nonneg (Nat.cast_nonneg _) s.small.le)
      ((le_div_iff₀ s.small).mp (Nat.lt_ceil.mp i.isLt).le)).val
  | .inr none => median m
  | .inr (some (true,k)) => median m + s.t*(1+s.ρ)^k.val
  | .inr (some (false,k)) => median m - s.t*(1+s.ρ)^k.val

def mark (m : p.Models b j) (i : s.Mark) :=
  let x := s.raw m i
  if 0 ≤ x ∧ x < 1 then x else 0

theorem range_mark (i : s.Mark) : 0 ≤ s.mark m i ∧ s.mark m i < 1 := by
  unfold mark
  dsimp only
  split
  · assumption
  · exact ⟨le_rfl,zero_lt_one⟩

theorem zero_mark : ∃ i, s.mark m i = 0 := by
  have u := s.small
  refine ⟨.inl ⟨0,Nat.ceil_pos.mpr (by positivity)⟩,?_⟩
  simp [mark,raw,Profile.Models.quantile]

def next (m : p.Models b j) (i : s.Mark) :=
  let f := fun k => if s.mark m i < s.mark m k then s.mark m k else 1
  f (Scan.minimum f).val

theorem successor (i : s.Mark) :
    s.mark m i < s.next m i ∧ s.next m i ≤ 1 ∧
      ∀ k, s.mark m i < s.mark m k → s.next m i ≤ s.mark m k := by
  let f := fun k => if s.mark m i < s.mark m k then s.mark m k else 1
  have hf (k) : s.mark m i < f k ∧ f k ≤ 1 := by
    unfold f
    split
    · exact ⟨by assumption,(s.range_mark m k).2.le⟩
    · exact ⟨(s.range_mark m i).2,le_rfl⟩
  refine ⟨(hf _).1,(hf _).2,fun k h => ?_⟩
  exact ((Scan.minimum_spec f).1 k).trans_eq (if_pos h)

def span (m : p.Models b j) (i : s.Mark) : Span :=
  ⟨s.mark m i,s.next m i,(s.range_mark m i).1,(s.successor m i).1,(s.successor m i).2.1⟩

theorem no_mark (i k : s.Mark) :
    ¬((s.span m i).a < s.raw m k ∧ s.raw m k < (s.span m i).b) := by
  rintro ⟨l,h⟩
  have valid : 0 ≤ s.raw m k ∧ s.raw m k < 1 :=
    ⟨(s.span m i).lo.trans l.le,h.trans_le (s.span m i).hi⟩
  have eq : s.mark m k = s.raw m k := if_pos valid
  rw [← eq] at l h
  exact h.not_ge ((s.successor m i).2.2 k l)

theorem refined (i : s.Mark) :
    let C := s.span m i
    (C.b ≤ median m ∨ median m ≤ C.a) ∧
    (b.cdf j C.b-b.cdf j C.a) * max ((C.b-C.a)^r-s.t^r) 0 ≤
      s.ρ^(r+1)*(max (C.a-median m) (median m-C.b))^r := by
  intro C
  have h := partition m C.lo C.hi C.lt.le m.median.property.1 s.ht s.small s.shape.hr
  apply h
  · intro n hn
    rcases hn.lt_or_eq with e|e
    · have hn' : n < ⌈1/s.ρ⌉₊ := Nat.lt_ceil.mpr ((lt_div_iff₀ s.small).mpr e)
      exact s.no_mark m i (.inl ⟨n,hn'⟩)
    · intro l
      have hv : (m.quantile (n*s.ρ) (mul_nonneg (Nat.cast_nonneg _) s.small.le) hn).val = 1 := by
        simp [Profile.Models.quantile,e]
      exact (l.2.trans_le C.hi).ne hv
  · exact s.no_mark m i (.inr none)
  · exact fun k hk => s.no_mark m i (.inr (some (true,⟨k,Nat.lt_succ_of_le hk⟩)))
  · exact fun k hk => s.no_mark m i (.inr (some (false,⟨k,Nat.lt_succ_of_le hk⟩)))

theorem gap (i : s.Mark) :
    let C := s.span m i
    C.b-C.a ≤ s.t ∨ s.t ≤ max (C.a-median m) (median m-C.b) := by
  intro C
  by_cases h : C.b-C.a ≤ s.t
  · exact .inl h
  right
  rcases (s.refined m i).1 with l|l
  · have g : ¬(C.a < median m-s.t ∧ median m-s.t < C.b) := by
      simpa only [raw,Fin.val_zero,pow_zero,mul_one] using
        s.no_mark m i (.inr (some (false,0)))
    exact le_max_of_le_right (by by_contra! t;exact g ⟨by linarith,by linarith⟩)
  · have g : ¬(C.a < median m+s.t ∧ median m+s.t < C.b) := by
      simpa only [raw,Fin.val_zero,pow_zero,mul_one] using
        s.no_mark m i (.inr (some (true,0)))
    exact le_max_of_le_left (by by_contra! t;exact g ⟨by linarith,by linarith⟩)

/-- The coarse table stores the regular quantiles first, the median
next, then each negative offset immediately before the positive one. -/
def markNumber : s.Mark → ℕ
  | .inl i => i.val
  | .inr none => ⌈1/s.ρ⌉₊
  | .inr (some (false,k)) => ⌈1/s.ρ⌉₊+1+2*k.val
  | .inr (some (true,k)) => ⌈1/s.ρ⌉₊+2+2*k.val

def markAddress (i : s.Mark) : Fin (Fintype.card s.Mark) :=
  ⟨s.markNumber i,by
    simp only [Mark,Fintype.card_sum,Fintype.card_fin,Fintype.card_option,
      Fintype.card_prod,Fintype.card_bool]
    rcases i with i|(_|⟨_|_,k⟩) <;> simp only [markNumber] <;> omega⟩

theorem markInjective : Function.Injective s.markAddress := by
  intro i j h
  have eq : s.markNumber i = s.markNumber j := congrArg Fin.val h
  clear h
  rcases i with i|(_|⟨_|_,i⟩) <;> rcases j with j|(_|⟨_|_,j⟩) <;>
    simp only [markNumber] at eq <;>
    first | rfl | omega | (have u : i = j := Fin.ext (by omega);rw [u])

def markOrder : s.Mark ≃ Fin (Fintype.card s.Mark) :=
  Equiv.ofBijective s.markAddress ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨s.markInjective,by rw [Fintype.card_fin]⟩)

def orderedMarks := List.ofFn s.markOrder.symm

theorem markIn (i : s.Mark) : i ∈ s.orderedMarks :=
  List.mem_ofFn.mpr ⟨_,s.markOrder.symm_apply_apply i⟩

theorem markCount : s.orderedMarks.length = Fintype.card s.Mark := List.length_ofFn

theorem markIndex {i : ℕ} (h : i < s.orderedMarks.length) :
    s.markNumber s.orderedMarks[i] = i := by
  change (s.markOrder (List.ofFn s.markOrder.symm)[i]).val = _
  rw [List.getElem_ofFn,Equiv.apply_symm_apply]

def initialMark : s.Mark := .inl ⟨0,Nat.ceil_pos.mpr (one_div_pos.mpr s.small)⟩

theorem initialMark_zero : s.mark m s.initialMark = 0 := by
  simp [initialMark,mark,raw,Profile.Models.quantile]

/-- Keep the incumbent on equality, as in the physical scan. -/
def prefer {A : Type} (f : A → ℝ) : A → List A → A
  | a, [] => a
  | a, i :: rest => prefer f (if f i < f a then i else a) rest

theorem prefer_min {A : Type} (f : A → ℝ) (a : A) (l : List A) :
    f (prefer f a l) ≤ f a ∧ ∀ i ∈ l, f (prefer f a l) ≤ f i := by
  induction l generalizing a with
  | nil => exact ⟨le_rfl,by simp⟩
  | cons i l ih =>
    let z := if f i < f a then i else a
    have u : f z ≤ f a ∧ f z ≤ f i := by
      unfold z
      split
      · exact ⟨LT.lt.le (by assumption),le_rfl⟩
      · exact ⟨le_rfl,le_of_not_gt (by assumption)⟩
    obtain ⟨lo,rest⟩ := ih z
    refine ⟨lo.trans u.1,fun j hj => ?_⟩
    rcases List.mem_cons.mp hj with rfl|h
    · exact lo.trans u.2
    · exact rest _ h

def target (m : p.Models b j) (x : ℝ) (k : s.Mark) :=
  if s.mark m k < x then -s.mark m k else 2

def chosen (m : p.Models b j) (x : ℝ) :=
  prefer (s.target m x) s.initialMark s.orderedMarks

theorem chosen_min (x : ℝ) (k : s.Mark) :
    s.target m x (s.chosen m x) ≤ s.target m x k :=
  (prefer_min _ _ _).2 _ (s.markIn k)

theorem choose_zero : s.chosen m 0 = s.initialMark := by
  have aux (l : List s.Mark) : prefer (s.target m 0) s.initialMark l = s.initialMark := by
    induction l with
    | nil => rfl
    | cons i l ih =>
      have ni : ¬s.target m 0 i < s.target m 0 s.initialMark := by
        simp [target,not_lt.mpr (s.range_mark m i).1,s.initialMark_zero m]
      rw [prefer,if_neg ni,ih]
  exact aux _

def label (m : p.Models b j) (x : ℝ) (hx : x ∈ Set.Icc (0:ℝ) 1) :
    {i // (s.span m i).mem x} := by
  refine ⟨s.chosen m x,?_⟩
  by_cases zero : x = 0
  · subst x
    rw [s.choose_zero m]
    have l : (s.span m s.initialMark).a = 0 := s.initialMark_zero m
    exact ⟨l.le,l.ge.trans (s.span m s.initialMark).lt.le⟩
  let i := s.chosen m x
  have px := lt_of_le_of_ne hx.1 (Ne.symm zero)
  have l : s.mark m i < x := by
    have t := s.chosen_min m x s.initialMark
    change s.target m x i ≤ _ at t
    unfold target at t
    rw [s.initialMark_zero m,if_pos px] at t
    by_contra h
    rw [if_neg h] at t
    norm_num at t
  refine ⟨l.le,?_⟩
  change x ≤ s.next m i
  let k := (Scan.minimum (fun k => if s.mark m i < s.mark m k then s.mark m k else 1)).val
  change x ≤ if s.mark m i < s.mark m k then s.mark m k else 1
  split
  · next h =>
    by_contra! v
    have t := s.chosen_min m x k
    change s.target m x i ≤ _ at t
    unfold target at t
    rw [if_pos l,if_pos v] at t
    linarith
  · exact hx.2

def edge (m : p.Models b j) (i : s.Edge) :=
  (m.edgeAt s.pos i.val (Nat.le_of_lt_succ i.isLt)).val

theorem ends : s.edge m 0 = 0 ∧ s.edge m (Fin.last s.N) = 1 := by
  have h := s.pos
  have q : (s.N:ℝ) ≠ 0 := by positivity
  simp [edge,Profile.Models.edgeAt,Profile.Models.quantile,q]

theorem inside (e : s.Edge) : s.edge m e ∈ Set.Icc (0:ℝ) 1 :=
  (m.edgeAt s.pos _ _).property.1

theorem uniform (i : Fin s.N) :
    s.edge m i.castSucc < s.edge m i.succ ∧
    b.cdf j (s.edge m i.succ) - b.cdf j (s.edge m i.castSucc) = 1/(s.N:ℝ) :=
  m.equal_mass s.pos i.isLt

end Scale

open Taylor Draft
theorem strong {a r δ σ : ℝ} (ha : |a| ≤ 1) (hr : 0 < r)
    (hd : (r+1)*|δ| ≤ 1/4) (hs : σ*a = |a|) (i : ℕ) :
    |partialSum a r δ i| ≤ 2 ∧ 2/3*|a| ≤ σ*partialSum a r δ i := by
  have e : partialSum a r δ i = a*(1 + ∑ k ∈ range i, b r δ (k+1)) := by
    rw [partialSum,← mul_sum,sum_range_succ',b,add_comm _ (1:ℝ)]
  have m := (abs_sum_le_sum_abs (fun k => b r δ (k+1)) (range i)).trans (tail_mass hr hd i)
  obtain ⟨hl,hu⟩ := abs_le.mp m
  have p : 0 ≤ 1 + ∑ k ∈ range i, b r δ (k+1) := by linarith
  rw [e,abs_mul,abs_of_nonneg p,← mul_assoc,hs]
  constructor
  · nlinarith [mul_le_mul_of_nonneg_right ha p]
  · nlinarith [abs_nonneg a]


variable {r ζ : ℝ} (s : Draft.Shape r ζ) (C : Span)
theorem signed {v σ : ℝ} (hu : v ∈ Set.Icc (0:ℝ) 1) (hv : ¬C.mem v)
    (hs : ∀ x, C.mem x → σ*V r (v-x) = |V r (v-x)|) (i : s.Key) :
    |s.psi C v i| ≤ 2 ∧ 2/3*|v-s.a C i.1|^r ≤ σ*s.psi C v i := by
  have m := s.anchor C i.1
  have e := strong (V_unit s.hr (dist_one hu (Span.unit m))) s.hr
    (s.off C hv i.1).2 (hs _ m) (s.deg i.2)
  simpa only [Draft.Shape.psi,if_neg hv,abs_V] using e

end FixedPoint.RatGame
