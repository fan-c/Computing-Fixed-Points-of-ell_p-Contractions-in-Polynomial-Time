import FixedPoint.Features
import FixedPoint.Round

/-! A finite product of intervals for the median hypotheses. The map tag
shares a single block across all endpoints assigned to one coarse interval. -/
noncomputable section
open Finset
namespace FixedPoint
open Features EAH

namespace Limits

def low (f : Prop) (b : Bool) (a : ℝ) : ℝ := by
  classical exact if f ∧ b = true then a else -1

def high (f : Prop) (b : Bool) (a : ℝ) : ℝ := by
  classical exact if f ∧ b = false then -a else 1

theorem spec {a : ℝ} (ha : 0 ≤ a) (f : Prop) (b : Bool) (x : ℝ) :
    (low f b a ≤ x ∧ x ≤ high f b a) ↔ |x| ≤ 1 ∧ (f → a ≤ sgnSide b * x) := by
  classical
  by_cases hf : f
  · cases b <;> simp [low,high,hf,sgnSide,abs_le] <;>
      constructor <;> intro h <;> repeat' first | constructor | linarith
  · simp [low,high,hf,abs_le]

def threshold {S : ℕ} (a : ℝ) (k : Key S) := if k.isSome then 0 else a

theorem forced {S : ℕ} {q : Block} {σ a : ℝ} (h : q.forced σ a) (k : Key S) :
    threshold a k ≤ σ * coeff q k := by
  rcases k with _|⟨i,b⟩
  · exact h.1
  cases b
  · exact h.2.2 i
  · exact h.2.1 i

theorem decoded {S : ℕ} (x : Key S → ℝ) {σ a : ℝ}
    (h : ∀ k, threshold a k ≤ σ * x k) : (decode x).forced σ a := by
  refine ⟨h none,fun i => ?_,fun i => ?_⟩
  · simp only [decode]
    split
    · next hi => exact h (some (⟨i,hi⟩,true))
    · simp
  · simp only [decode]
    split
    · next hi => exact h (some (⟨i,hi⟩,false))
    · simp

end Limits

variable {J E A C : Type} [Fintype J] [Fintype A]
  {P : Problem J} {a : Atoms J A} {w : J → Law A} {g : Grid P a w E}

structure Labels (g : Grid P a w E) (C : Type) where
  tag : J → E → C
  rep : J → C → E
  same : ∀ j e f, g.C j e = g.C j f → tag j e = tag j f
  cover : ∀ j e, g.C j (rep j (tag j e)) = g.C j e

abbrev CoarseKeys (J C : Type) (S : ℕ) := Columns (Hyp J) J C S
namespace Labels
open Limits
variable (L : Labels g C)

def restrict (l : Hyp J) (j : J) (c : C) :=
  j = l.1 ∧ ¬(g.C j (L.rep j c)).last ∧ l.2 ≠ side (g.m j) (g.C j (L.rep j c)).c

def bound (j : J) (c : C) (k : Key g.S) := threshold (g.α j (L.rep j c)) k

def box : Box (CoarseKeys J C g.S) where
  lo i := low (L.restrict i.1 i.2.1 i.2.2.1) i.1.2 (L.bound i.2.1 i.2.2.1 i.2.2.2)
  hi i := high (L.restrict i.1 i.2.1 i.2.2.1) i.1.2 (L.bound i.2.1 i.2.2.1 i.2.2.2)

theorem criterion (x : CoarseKeys J C g.S → ℝ) :
    L.box.inside x ↔ ∀ l j c k, |x (l,j,c,k)| ≤ 1 ∧
      (L.restrict l j c → L.bound j c k ≤ sgnSide l.2 * x (l,j,c,k)) := by
  have hb (j : J) (c : C) (k : Key g.S) : 0 ≤ L.bound j c k := by
    unfold bound threshold
    split
    · exact le_rfl
    · exact g.α_nonneg _ _
  constructor
  · exact fun h l j c k => (spec (hb j c k) _ _ _).mp (h (l,j,c,k))
  · rintro h ⟨l,j,c,k⟩
    exact (spec (hb j c k) _ _ _).mpr (h l j c k)

def blocks (q : ∀ l, g.Guess l) (l : Hyp J) (j : J) (c : C) :=
  (q l).val j (L.rep j c)

def flat (q : ∀ l, g.Guess l) (i : CoarseKeys J C g.S) :=
  coeff (L.blocks q i.1 i.2.1 i.2.2.1) i.2.2.2

theorem encode (q : ∀ l, g.Guess l) : L.box.inside (L.flat q) := by
  rw [L.criterion]
  refine fun l j c k => ⟨coeff_box ((q l).property.1 j (L.rep j c)) k, ?_⟩
  rintro ⟨rfl,hn,hs⟩
  exact forced ((q l).property.2.2 _ hn hs) k

theorem valid (i : CoarseKeys J C g.S) : L.box.lo i ≤ L.box.hi i := by
  let q := fun l => Classical.choice (g.guesses_exist l)
  exact le_trans (L.encode q i).1 (L.encode q i).2

theorem bounded (i : CoarseKeys J C g.S) : -2 ≤ L.box.lo i ∧ L.box.hi i ≤ 2 := by
  rcases i with ⟨l,j,c,k⟩
  have h : 0 ≤ L.bound j c k := by
    unfold bound threshold
    split
    · exact le_rfl
    · exact g.α_nonneg _ _
  simp only [box, low, high]
  split_ifs <;> constructor <;> linarith

theorem lift (x : CoarseKeys J C g.S → ℝ) (hx : L.box.inside x) :
    ∃ q : ∀ l, g.Guess l, ∀ l j e,
      (q l).val j e = decode (S := g.S) (fun k => x (l,j,L.tag j e,k)) := by
  have h := (L.criterion x).mp hx
  let f := fun (l : Hyp J) (j : J) (e : E) (k : Key g.S) => x (l,j,L.tag j e,k)
  have ok : ∀ l, ∃ q : g.Guess l, q.val = fun j e => decode (f l j e) := by
    intro l
    refine ⟨⟨_, fun j e => decode_feasible _ (fun k => (h l j (L.tag j e) k).1), ?_, ?_⟩,rfl⟩
    · intro j e e' he
      simp [L.same j e e' he]
    · intro e hn hs
      apply decoded
      intro k
      have hr : L.restrict l l.1 (L.tag l.1 e) := by
        simp only [restrict,L.cover]; exact ⟨trivial,hn,hs⟩
      simpa only [bound,Grid.α,L.cover] using (h l l.1 (L.tag l.1 e) k).2 hr
  choose q hq using ok
  exact ⟨q,fun l j e => congrFun (congrFun (hq l) j) e⟩

end Labels
end FixedPoint
