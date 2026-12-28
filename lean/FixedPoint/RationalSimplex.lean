import FixedPoint.RationalInner

noncomputable section
open Finset Real
namespace FixedPoint.RatGame.Local

open One.Paper Draft
variable {r ζ : ℝ} (s : Draft.Shape r ζ) (C : Span)

theorem bracket {f : ℕ → ℝ} (a : 0 < f 0) (b : f s.N ≤ 0) (e : ∀ i, f i ∈ Q) :
    (s.bracket f a b).val.t ∈ Q :=
  Q.div_mem (e _) (Q.sub_mem (e _) (e _))

theorem mixQ {t a b : ℝ} (ht : t ∈ Q) (ha : a ∈ Q) (hb : b ∈ Q) :
    mix t a b ∈ Q := by unfold mix;rational_data

variable (h : C.a ∈ Q ∧ C.b ∈ Q)
include h

theorem node (i : ℕ) : s.nodeI C i ∈ Q := by
  obtain ⟨l,u⟩ := h
  unfold Shape.nodeI Shape.pitchI
  rational_data

theorem physical {a : s.Site} (ht : a.t ∈ Q) : s.xI C a ∈ Q :=
  mixQ ht (node _ _ h _) (node _ _ h _)

theorem encode {z : ℝ} (hz : C.mem z) (e : z ∈ Q) : (s.encodeI C z hz).val.t ∈ Q := by
  unfold Shape.encodeI
  split
  · exact Q.zero_mem
  · rename_i hn
    exact bracket s (f := fun i => z-s.nodeI C i)
      (by dsimp only;rw [(s.stepsI C).2.2.1];linarith)
      (by dsimp only;rw [(s.stepsI C).2.2.2];linarith [hz.2])
      (fun i => Q.sub_mem e (node _ _ h i))

variable (hr : r ∈ Q)
include hr

theorem coeff (i : ℕ) (k : s.Key) : s.φ₀I C i k ∈ Q := by
  have y := node s C h i
  obtain ⟨l,u⟩ := h
  have a (j : s.Tag) : s.θ C j (s.nodeI C i) ∈ Q := by
    simp only [Shape.θ,Shape.width,Shape.a,Shape.b,Shape.inn,Shape.out,Shape.rad,Shape.μ]
    split_ifs <;> rational_data
  unfold Shape.φ₀I Shape.vertex
  dsimp only
  split
  · generalize s.locate C (s.nodeI C i) _ = j
    have hx := a j.val
    unfold Shape.massAt
    cases k.2 <;> simp only [Option.elim,Draft.mass] <;> rational_data
  · exact Q.zero_mem

theorem entry {a : s.Site} (ht : a.t ∈ Q) (k : s.Key) : s.φI C a k ∈ Q :=
  mixQ ht (coeff _ _ h hr _ _) (coeff _ _ h hr _ _)

theorem answer {q : s.Key → ℝ} (hq : ∀ i, q i ∈ Q) :
    (s.respondI C q).val.t ∈ Q := by
  have e : ∀ i, Shape.dot (s.φ₀I C i) q ∈ Q :=
    fun i => Q.sum_mem fun k _ => Q.mul_mem (coeff s C h hr i k) (hq k)
  unfold Shape.respondI
  generalize s.cornersI C = z
  rcases z with ⟨a,b,c,d⟩
  dsimp only
  split
  · exact Q.zero_mem
  split
  · exact Q.one_mem
  rename_i hn hu
  exact bracket s (lt_of_not_ge hn) (le_of_not_ge hu) e

end FixedPoint.RatGame.Local
