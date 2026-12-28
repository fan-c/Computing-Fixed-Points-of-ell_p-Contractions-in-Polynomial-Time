import FixedPoint.DraftRewards

/-! Profile update. A common subdivision is introduced inside a
proposition. Only the unnormalised step profiles pass to the next game. -/
noncomputable section
open Finset Real
namespace FixedPoint.Draft.View
variable {J : Type} [Fintype J] [Nonempty J] [DecidableEq J]
  {P : Problem J} (s : Scale (P.p-1) P.ζ) {b : State J} (w : View b)

def keys (j : J) : Finset ℝ :=
  insert (w.m j) (((univ : Finset s.Edge).image (w.v s j)) ∪
    ((univ.image (fun e => (w.C s j e).a)) ∪ (univ.image (fun e => (w.C s j e).b))))

omit [Nonempty J] [DecidableEq J] in
theorem key_count (j : J) : (w.keys s j).card ≤ 3*(s.N+1)+1 := by
  have bound (f : s.Edge → ℝ) : (univ.image f).card ≤ s.N+1 :=
    card_image_le.trans_eq (by simp [Scale.Edge])
  refine (card_insert_le _ _).trans (Nat.add_le_add ?_ le_rfl)
  refine (card_union_le _ _).trans ?_
  have h := Nat.add_le_add (bound (w.v s j)) ((card_union_le _ _).trans
    (Nat.add_le_add (bound (fun e => (w.C s j e).a)) (bound (fun e => (w.C s j e).b))))
  exact h.trans (by omega)

omit [Nonempty J] [DecidableEq J] in
theorem align : ∃ d, Aligned s w d := by
  classical
  let list := insert w.m
    (univ.image (fun e j => w.v s j e) ∪
      (univ.image (fun e j => (w.C s j e).a) ∪ univ.image (fun e j => (w.C s j e).b)))
  obtain ⟨d,h,sep⟩ := Cuts.all b list
  refine ⟨d,⟨_,h⟩,sep w.m (mem_insert_self _ _),?_,?_,?_⟩
  · intro j e
    exact sep (fun j => w.v s j e)
      (mem_insert_of_mem (mem_union_left _ (mem_image_of_mem _ (mem_univ e)))) j
  · intro j e
    exact sep (fun j => (w.C s j e).a)
      (mem_insert_of_mem (mem_union_right _ (mem_union_left _ (mem_image_of_mem _ (mem_univ e))))) j
  · intro j e
    exact sep (fun j => (w.C s j e).b)
      (mem_insert_of_mem (mem_union_right _ (mem_union_right _ (mem_image_of_mem _ (mem_univ e))))) j

variable {s w} {d : State J}

omit [Nonempty J] [DecidableEq J] in
theorem Aligned.separation (h : Aligned s w d) (j : J) (x : ℝ) (hx : x ∈ w.keys s j) :
    d.separates j x := by
  simp only [keys,mem_insert,mem_union,mem_image,mem_univ,true_and] at hx
  rcases hx with rfl|⟨e,rfl⟩|⟨e,rfl⟩|⟨e,rfl⟩
  · exact h.mid j
  · exact h.fine j e
  · exact h.left j e
  · exact h.right j e

namespace Ticket
variable (t : w.Ticket s)

omit [Nonempty J] in
theorem flat (j : J) {x y : ℝ} (h : sameOn (w.keys s j) x y) :
    t.reward j x = t.reward j y := by
  have hm := h _ (mem_insert_self _ _)
  have hf (e) : sameAt (w.v s j e) x y :=
    h _ (mem_insert_of_mem (mem_union_left _ (mem_image_of_mem _ (mem_univ e))))
  have hl (e) : sameAt (w.C s j e).a x y :=
    h _ (mem_insert_of_mem (mem_union_right _ (mem_union_left _ (mem_image_of_mem _ (mem_univ e)))))
  have hr (e) : sameAt (w.C s j e).b x y :=
    h _ (mem_insert_of_mem (mem_union_right _ (mem_union_right _ (mem_image_of_mem _ (mem_univ e)))))
  have a : (∃ i, t.inc i j x) ↔ ∃ i, t.inc i j y :=
    exists_congr fun _ => and_congr (hf _).1 (hf _).2
  have e : side (w.m j) x = side (w.m j) y := by
    unfold side
    simp only [← not_le,hm.2]
  have u : t.other j x ↔ t.other j y := by rw [other,other,e]
  have z (i) : (w.C s j i).mem x ↔ (w.C s j i).mem y := and_congr (hl i).1 (hr i).2
  simp only [reward,a,u,residual,Ej,error,z]

def push (j : J) : Profile where
  marks := (w.axis j).marks ∪ w.keys s j
  f x := (w.axis j).f x*(1+t.reward j x/2)
  flat x y h := by
    rw [(w.axis j).flat x y (fun _ hu => h _ (mem_union_left _ hu)),
      t.flat j (fun _ hu => h _ (mem_union_right _ hu))]

omit [Nonempty J] in
theorem push_size (j : J) : (t.push j).marks.card ≤ (w.axis j).marks.card + (3*(s.N+1)+1) :=
  (card_union_le _ _).trans (Nat.add_le_add le_rfl (w.key_count s j))

def after (d : State J) : State J where
  N := d.N
  m := d.m
  w j := (d.w j).step (fun i => t.reward j (d.center.u j i)) (fun _ => t.nonneg _ _)
  zero j i e := by simp only [Law.step,d.zero j i e,zero_mul,zero_div]

theorem model (h : Aligned s w d) (j : J) : (t.push j).Models (t.after d) j := by
  obtain ⟨_,cuts⟩ := h.cuts
  obtain ⟨a,ha,form⟩ := w.valid j
  have hf : b.form j (fun x => (w.axis j).f x/a) := by
    intro i x g
    rw [div_mul_eq_mul_div,form i x g,mul_div_cancel_left₀ _ ha.ne']
  let z := 1 + (d.w j).avg (fun i => t.reward j (d.center.u j i))/2
  have hz : 0 < z := by
    have u := (d.w j).ge (fun i => t.nonneg j (d.center.u j i))
    unfold z;positivity
  refine ⟨a*z,mul_pos ha hz,fun i x hx => ?_⟩
  change d.inter j i x at hx
  have hu : d.inter j i (d.center.u j i) := by
    dsimp [State.center,State.inter]
    constructor <;> linarith [hx.1,hx.2]
  have e := t.flat j (x := d.center.u j i) (y := x)
    (fun u g => State.separated (h.separation j u g) hu hx)
  change (w.axis j).f x*(1+t.reward j x/2)*(d.hi j i-d.lo j i) =
    a*z*((d.w j).w i*(1+t.reward j (d.center.u j i)/2)/z)
  rw [cuts.form hf i x hx,e]
  field_simp

theorem progress (small : Budget s) (h : Aligned s w d) {a : J → ℝ}
    (ha : InCube a) (fix : P.F a = a) :
    rexp gain * b.potential a P.ρ ≤ (t.after d).potential a P.ρ := by
  obtain ⟨_,c⟩ := h.cuts
  obtain ⟨sub⟩ := c.sub
  let R := fun j i => t.reward j (d.center.u j i)
  have ok : Valid d.w (d.whole a P.ρ) R := by
    refine ⟨fun _ _ => t.nonneg _ _,fun y hy => ?_,t.cost small h⟩
    apply t.cover ha fix (y := d.center.point y) (fun j => d.center.cube _ _)
    intro j
    have l := (hy j).1.trans (d.centered j (y j)).1
    have u := (d.centered j (y j)).2.trans (hy j).2
    rw [Atoms.point,abs_le]
    constructor <;> linarith
  exact (mul_le_mul_of_nonneg_left (sub.potential a P.ρ) (Real.exp_pos _).le).trans (mass_step ok)

end Ticket
end FixedPoint.Draft.View
