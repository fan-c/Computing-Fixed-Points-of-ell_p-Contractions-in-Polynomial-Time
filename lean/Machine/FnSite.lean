import Machine.FnSiteTie

noncomputable section
namespace FixedPoint.Online.Proof.Rational
open Bits Cells Selection RatGame
variable {S : Type} {p : Env S} {a v u : Point S} {m n i j k w : ℕ}
  {b : Tariff.Size} {D : Band b} {x y r₀ : ℝ}

open Draft
variable {ζ : ℝ} {s : Shape r₀ ζ} {C : Span}

def index (s : Shape r₀ ζ) (C : Span) (x : ℝ) := (x-C.a)*(s.cells C:ℝ)/(C.b-C.a)
def firstCell (s : Shape r₀ ζ) (C : Span) (x : ℝ) := min (s.cells C-1) ⌊index s C x⌋₊
def fractionAt (s : Shape r₀ ζ) (C : Span) (x : ℝ) := index s C x-firstCell s C x

theorem indexBound (s : Shape r₀ ζ) (e : C.mem x) :
    0 ≤ index s C x ∧ index s C x ≤ (s.cells C:ℝ) := by
  have w := sub_pos.mpr C.lt
  refine ⟨div_nonneg (mul_nonneg (sub_nonneg.mpr e.1) (Nat.cast_nonneg _)) w.le,?_⟩
  unfold index
  rw [div_le_iff₀ w,mul_comm (s.cells C:ℝ)]
  exact mul_le_mul_of_nonneg_right (sub_le_sub_right e.2 _) (Nat.cast_nonneg _)

theorem firstLT (s : Shape r₀ ζ) (C : Span) (x : ℝ) : firstCell s C x < s.cells C :=
  lt_of_le_of_lt (min_le_left _ _) (Nat.sub_lt (s.cell_count C).1 (by decide))

theorem fractionBounds (s : Shape r₀ ζ) (e : C.mem x) : fractionAt s C x ∈ Set.Icc (0:ℝ) 1 := by
  obtain ⟨pos,le⟩ := indexBound s e
  unfold fractionAt firstCell
  refine ⟨sub_nonneg.mpr ((Nat.cast_le.mpr (min_le_right _ _)).trans (Nat.floor_le pos)),?_⟩
  rw [sub_le_iff_le_add',Nat.cast_min,← min_add_add_right]
  apply le_min
  · rw [Nat.cast_sub (s.cell_count C).1,Nat.cast_one,sub_add_cancel]
    exact le
  · exact (Nat.lt_floor_add_one _).le

def directSite (s : Shape r₀ ζ) (C : Span) (x : ℝ) (e : C.mem x) : s.Site :=
  ⟨firstCell s C x,fractionAt s C x,(firstLT s C x).trans_le (s.cell_count C).2,
    fractionBounds s e⟩

theorem directPoint (s : Shape r₀ ζ) (e : C.mem x) :
    s.xI C (directSite s C x e) = x := by
  have h := firstLT s C x
  have w := (sub_pos.mpr C.lt).ne'
  have count : (s.cells C:ℝ) ≠ 0 := by exact_mod_cast (s.cell_count C).1.ne'
  have eq : index s C x * s.pitchI C = x-C.a := by
    unfold index Shape.pitchI;field_simp
  change mix (fractionAt s C x) (s.nodeI C (firstCell s C x))
    (s.nodeI C (firstCell s C x+1)) = x
  rw [Shape.nodeI,Shape.nodeI,min_eq_left h.le,min_eq_left h,Nat.cast_succ,fractionAt,mix]
  linear_combination eq

theorem directFeatures (s : Shape r₀ ζ) (e : C.mem x) :
    s.φI C (directSite s C x e) = s.φI C (s.encodeI C x e).val :=
  featureUnique _ _ ((directPoint s e).trans (s.encodeI C x e).property.symm)

theorem cellWidth (s : Shape r₀ ζ) (C : Span) (e : s.bits ≤ w) :
    Short w (s.cells C) := (Bits.small (n:=s.bits) (i:=s.cells C) (s.cell_count C).2).up e

theorem firstWidth (s : Shape r₀ ζ) (C : Span) (x : ℝ) (e : s.bits ≤ w) :
    Short w (firstCell s C x) :=
  (Bits.small (n:=s.bits) (i:=firstCell s C x)
    ((firstLT s C x).le.trans (s.cell_count C).2)).up e

end FixedPoint.Online.Proof.Rational
