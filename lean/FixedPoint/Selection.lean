import FixedPoint.CoarseGame

/-! Testing a supported hypothesis by the signs of its mean gradient.
All conditional tests can use the same product of coefficient intervals. -/
noncomputable section
open Finset
namespace FixedPoint
open Features EAH

namespace EAH.Box

variable {I B : Type} [Fintype I] [Fintype B] (P : Box I)

def corner (u : I → ℝ) (i : I) := if 0 ≤ u i then P.hi i else P.lo i

omit [Fintype I] in
theorem corner_mem (h : ∀ i, P.lo i ≤ P.hi i) (u : I → ℝ) : P.inside (P.corner u) := by
  intro i
  unfold corner
  split <;> simp [h]

theorem maximum (μ : Law B) (g : B → I → ℝ) (x : I → ℝ) (hx : P.inside x) :
    μ.avg (fun b => ∑ i, g b i*x i) ≤
      μ.avg (fun b => ∑ i, g b i*P.corner (fun i => μ.avg fun b => g b i) i) := by
  simp only [Law.sum,Law.right]
  refine sum_le_sum fun i _ => ?_
  unfold corner
  split
  · next hi => exact mul_le_mul_of_nonneg_left (hx i).2 hi
  · next hi => exact mul_le_mul_of_nonpos_left (hx i).1 (le_of_not_ge hi)

end EAH.Box

namespace Round
variable {J E A C B X : Type} [Fintype J] [Nonempty J] [DecidableEq J] [Fintype E]
  [DecidableEq E] [Fintype A] [Fintype C] [DecidableEq C] [Fintype B] [Fintype X]
  {P : Problem J} {a : Atoms J A} {w : J → Law A} {g : Grid P a w E}

variable (r : Round g X B) (L : Labels g C) (l : Hyp J)

def grad (b : B) (i : CoarseKeys J C g.S) :=
  gradient L.tag (r.boxes l b).c (Frame.normal g) l i

def corner := L.box.corner (fun i => (r.μ l).avg (fun b => r.grad L l b i))

def score := (r.μ l).avg (fun b =>
  (∑ i, r.grad L l b i*r.corner L l i) + g.margin * D (r.boxes l b).c g.α)

def value (q : g.Guess l) := (r.μ l).avg (fun b =>
  pairing (r.boxes l b).c (g.read q.val) + g.margin * D (r.boxes l b).c g.α)

omit [Nonempty J] in
theorem score_eq (q : ∀ l, g.Guess l) (x : CoarseKeys J C g.S → ℝ)
    (eq : ∀ l j e, (q l).val j e = decode (S := g.S) (fun k => x (l,j,L.tag j e,k))) :
    r.value l (q l) = (r.μ l).avg (fun b =>
      (∑ i, r.grad L l b i*x i) + g.margin * D (r.boxes l b).c g.α) := by
  unfold value
  apply Law.congr_pos
  intro b _
  let p := fun (l : Hyp J) (j : J) (c : C) => decode (S := g.S) (fun k => x (l,j,c,k))
  have h := gradient_eq L.tag (r.boxes l b).c (Frame.normal g) l p g.S
  simp only [p,decode_eq] at h
  simp only [grad,h]
  unfold Grid.read
  simp only [eq, Frame.normal]

omit [Nonempty J] in
theorem good_iff : r.good l ↔ 0 < r.π.w l ∧ r.score L l ≤ 2*P.ζ := by
  refine and_congr_right fun _ => ?_
  constructor
  · intro test
    obtain ⟨q,hq⟩ := L.lift (r.corner L l) (L.box.corner_mem L.valid _)
    have h : r.value l (q l) ≤ 2*P.ζ := test (q l)
    rw [r.score_eq L l q _ hq] at h
    exact h
  · intro h q
    let z : ∀ k, g.Guess k := fun k => if h : k = l then h.symm ▸ q else Classical.choice (g.guesses_exist k)
    have eq : z l = q := by simp [z]
    have he (b : B) : ∑ i, r.grad L l b i * L.flat z i = pairing (r.boxes l b).c (g.read q.val) := by
      have hb := gradient_eq L.tag (r.boxes l b).c (Frame.normal g) l (L.blocks z) g.S
      have hp (j : J) (e : E) : L.blocks z l j (L.tag j e) = q.val j e := by
        rw [Labels.blocks,eq]; exact q.property.2.1 _ _ _ (L.cover j e)
      simp only [hp] at hb
      exact hb
    have le := L.box.maximum (r.μ l) (r.grad L l) _ (L.encode z)
    simp only [he] at le
    unfold score at h
    rw [Law.add] at h ⊢
    exact (add_le_add le le_rfl).trans h

theorem select : ∃ l, 0 < r.π.w l ∧ r.score L l ≤ 2*P.ζ := by
  obtain ⟨l,hl⟩ := r.has_good
  exact ⟨l,(r.good_iff L l).mp hl⟩

end Round
end FixedPoint
