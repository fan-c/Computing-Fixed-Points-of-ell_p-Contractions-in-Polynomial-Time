import FixedPoint.DraftInner

/-! Quantile cells and the common refinement of the manuscript marks.
A coarse block is addressed by a left mark. Coincident or out-of-range
marks alias an interval. A fixed scan breaks ties at shared endpoints. -/
noncomputable section
open Finset Real
namespace FixedPoint.Draft

structure Scale (r ζ : ℝ) where
  shape : Shape r ζ
  N : ℕ
  pos : 0 < N
  ρ : ℝ
  small : 0 < ρ
  half : ρ ≤ 1/2
  t : ℝ
  ht : 0 < t
  le : t ≤ 1
  exact : t^r = ζ

namespace Scale
variable {r ζ : ℝ} (s : Scale r ζ)

abbrev Mark := Fin ⌈1/s.ρ⌉₊ ⊕ Option (Bool × Fin (layers s.t s.ρ+1))
abbrev Edge := Fin (s.N+1)
instance mark_ne : Nonempty s.Mark := ⟨Sum.inr none⟩

theorem budget : Fintype.card s.Mark ≤ coarseCount ζ r s.ρ := by
  have h := layer_count s.ht s.le s.shape.hr s.small s.half
  rw [s.exact] at h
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
    (b.cdf j C.b-b.cdf j C.a) * max ((C.b-C.a)^r-ζ) 0 ≤
      s.ρ^(r+1)*(max (C.a-median m) (median m-C.b))^r := by
  intro C
  have h := partition m C.lo C.hi C.lt.le m.median.property.1 s.ht s.small s.shape.hr
  rw [s.exact] at h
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

def label (m : p.Models b j) (x : ℝ) (hx : x ∈ Set.Icc (0:ℝ) 1) :
    {i // (s.span m i).mem x} := by
  let f := fun k => if s.mark m k ≤ x then -s.mark m k else 2
  let i := (Scan.minimum f).val
  have le (k) : f i ≤ f k := (Scan.minimum_spec f).1 k
  have l : s.mark m i ≤ x := by
    obtain ⟨k,hk⟩ := s.zero_mark m
    have t := le k
    unfold f at t
    rw [hk,if_pos hx.1] at t
    by_contra h
    rw [if_neg h] at t
    norm_num at t
  refine ⟨i,l,?_⟩
  change x ≤ s.next m i
  let k := (Scan.minimum (fun k => if s.mark m i < s.mark m k then s.mark m k else 1)).val
  change x ≤ if s.mark m i < s.mark m k then s.mark m k else 1
  split
  · next h =>
    by_contra! v
    have t := le k
    unfold f at t
    rw [if_pos l,if_pos v.le] at t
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
end FixedPoint.Draft
