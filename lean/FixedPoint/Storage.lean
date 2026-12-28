import FixedPoint.Schedule

/-! Compression of the real step weights. Even though the proof tracks
masses on a fine mesh, the density changes only at explicitly listed knots. -/
noncomputable section
open Finset
namespace FixedPoint
variable {J : Type} {b t : State J} {j : J}

def sameAt (z x y : ℝ) := (z ≤ x ↔ z ≤ y) ∧ (x ≤ z ↔ y ≤ z)
def sameOn (s : Finset ℝ) (x y : ℝ) := ∀ z ∈ s, sameAt z x y
def State.inter (b : State J) (j : J) (i : Fin b.N) (x : ℝ) :=
  b.lo j i < x ∧ x < b.hi j i

def State.form (b : State J) (j : J) (f : ℝ → ℝ) :=
  ∀ i x, b.inter j i x → (b.w j).w i = f x * (b.hi j i-b.lo j i)

def State.stored (b : State J) (n : ℕ) :=
  ∀ j, ∃ (s : Finset ℝ) (f : ℝ → ℝ), s.card ≤ n ∧ b.form j f ∧
    ∀ x y, sameOn s x y → f x = f y

theorem State.separated {z x y : ℝ} {i : Fin b.N} (h : b.separates j z)
    (hx : b.inter j i x) (hy : b.inter j i y) : sameAt z x y := by
  rcases h i with h|h
  · have h₁ := h.trans_lt hx.1
    have h₂ := h.trans_lt hy.1
    exact ⟨iff_of_true h₁.le h₂.le,iff_of_false h₁.not_ge h₂.not_ge⟩
  · have h₁ := hx.2.trans_le h
    have h₂ := hy.2.trans_le h
    exact ⟨iff_of_false h₁.not_ge h₂.not_ge,iff_of_true h₁.le h₂.le⟩

theorem State.form.split {f : ℝ → ℝ} (hf : b.form j f) (v : J → ℝ) :
    (b.splitAt v).form j f := by
  refine b.each_child ?_ ?_
  · intro i x hx
    unfold inter at hx
    obtain ⟨a,d,_⟩ := b.pieces j i v
    rw [a,d] at hx
    have h := hf i x ⟨hx.1,hx.2.trans_le ((b.m j).bounds (v j) i).2⟩
    rw [a,d]
    exact (b.cutL j i v).trans (b.left_integral j i h (v j))
  · intro i x hx
    unfold inter at hx
    obtain ⟨_,_,a,d⟩ := b.pieces j i v
    rw [a,d] at hx
    have h := hf i x ⟨lt_of_le_of_lt ((b.m j).bounds (v j) i).1 hx.1,hx.2⟩
    have e : b.leftMass j i (v j) = f x*((b.m j).middle (v j) i - b.lo j i) :=
      b.left_integral j i h _
    rw [a,d]
    apply (b.cutR j i v).trans
    rw [rightMass,h,e];ring

theorem Cuts.form {n : ℕ} (h : Cuts b n t) {f : ℝ → ℝ} (hf : b.form j f) :
    t.form j f := by
  induction h with
  | start => exact hf
  | step _ x ih => exact ih.split x

def ends {E : Type} [Fintype E] (B : ℝ) (g : E → Tile) :=
  univ.image (fun e => (g e).c-B*(g e).h) ∪ univ.image (fun e => (g e).c+B*(g e).h)
theorem end_count {E : Type} [Fintype E] (B : ℝ) (g : E → Tile) :
    (ends B g).card ≤ 2*Fintype.card E := by
  rw [two_mul]
  exact (card_union_le _ _).trans (Nat.add_le_add
    (card_image_le.trans_eq card_univ) (card_image_le.trans_eq card_univ))

theorem same_window {C : Tile} {B x y : ℝ}
    (a : sameAt (C.c-B*C.h) x y) (b : sameAt (C.c+B*C.h) x y) :
    C.W B x ↔ C.W B y := by
  have e (z : ℝ) : |z-C.c| ≤ B*C.h ↔ C.c-B*C.h ≤ z ∧ z ≤ C.c+B*C.h := by
    rw [abs_le]
    constructor <;> rintro ⟨p,q⟩ <;> constructor <;> linarith
  simp only [Tile.W,window,e,a.1,b.2]

theorem window_on {E : Type} [Fintype E] {B x y : ℝ} {g : E → Tile}
    (h : sameOn (ends B g) x y) (e : E) : (g e).W B x ↔ (g e).W B y :=
  same_window (h _ (mem_union_left _ (mem_image_of_mem _ (mem_univ e))))
    (h _ (mem_union_right _ (mem_image_of_mem _ (mem_univ e))))

theorem interior_window {C : Tile} {B x y : ℝ} {i : Fin b.N} (ha : b.align j B C)
    (hx : b.inter j i x) (hy : b.inter j i y) : C.W B x ↔ C.W B y := by
  by_cases e : C.last
  · simp [Tile.W,window,e]
  · exact same_window (State.separated (ha e).1 hx hy) (State.separated (ha e).2 hx hy)

variable [Fintype J] {P : Problem J}
namespace Round
variable {E A X B : Type} [Fintype E] [Fintype A] [Fintype X] [Fintype B] [DecidableEq E]
    {a : Atoms J A} {w : J → Law A} {g : Grid P a w E} (r : Round g X B)
    (l : Hyp J) (j : J)

def rate (x : ℝ) :=
  rewards (r.μ l) (fun i => (r.boxes l i).c) g.α
    (fun j e u => g.β*g.α j e*flag ((g.C j e).W g.B u))
    (fun j u => (j=l.1 ∧ side (g.m j) u ≠ l.2) ∨ ∃ i, ((r.boxes l i).fine j).W g.B u)
    P.M g.margin j x

theorem rate_eq (i : A) : r.R l j i = r.rate l j (a.u j i) := rfl

theorem same_rate {x y : ℝ} (hm : sameAt (g.m j) x y)
    (hc : ∀ e, (g.C j e).W g.B x ↔ (g.C j e).W g.B y)
    (hf : ∀ i, ((r.boxes l i).fine j).W g.B x ↔ ((r.boxes l i).fine j).W g.B y) :
    r.rate l j x = r.rate l j y := by
  have he : side (g.m j) x = side (g.m j) y := by
    simp only [side,←not_le,hm.2]
  simp only [rate,rewards,Ej,hc,hf,he]

def marks := ({g.m j} ∪ ends g.B (g.C j)) ∪
    ends g.B (fun i => (r.boxes l i).fine j)

theorem on_marks {x y : ℝ} (h : sameOn (r.marks l j) x y) :
    r.rate l j x = r.rate l j y := by
  exact r.same_rate l j (h _ (by simp [marks]))
    (window_on (g := g.C j) (fun z hz => h z (mem_union_left _ (mem_union_right _ hz))))
    (window_on (g := fun i => (r.boxes l i).fine j) (fun z hz => h z (mem_union_right _ hz)))

theorem count_marks : (r.marks l j).card ≤ 1 + 2*Fintype.card E + 2*Fintype.card B := by
  refine (card_union_le _ _).trans (Nat.add_le_add ?_ (end_count _ _))
  exact (card_union_le _ _).trans (Nat.add_le_add (card_singleton _).le (end_count _ _))

end Round
def Problem.knots (P : Problem J) := 1 + 2*P.ne + 2*(P.outerDim+1)

theorem Problem.initial_density [Nonempty J] (P : Problem J) : P.start.stored 0 := by
  intro j
  refine ⟨∅,fun _ => 1,by simp,?_,fun _ _ _ => rfl⟩
  intro i x _
  rw [one_mul]
  rfl

variable [DecidableEq J]

theorem Stage.compressed {n : ℕ} (s : Stage P b) (old : b.stored n)
    {w'} (h : s.Failure w') : (s.r.after w' (s.failure h)).stored (n+P.knots) := by
  cases h with
  | @reply B inst R small cells l selected step =>
    intro j
    obtain ⟨S,f,sc,hf,loc⟩ := old j
    obtain ⟨ha,⟨_,_,cuts⟩,med,coarse,fine⟩ := s.windows
    let g := fun x => f x*(1+R.rate l j x/2) / (1+(s.r.t.w j).avg (R.R l j)/2)
    refine ⟨S ∪ R.marks l j,g,?_,?_,?_⟩
    · have hm := R.count_marks l j
      rw [Fintype.card_fin] at hm
      have hne := s.fine
      unfold Problem.knots
      exact (card_union_le _ _).trans (Nat.add_le_add sc (by omega))
    · intro i x hi
      change s.r.t.inter j i x at hi
      have hy : s.r.t.inter j i (s.r.a.u j i) := by
        rw [ha]
        dsimp [State.center,State.inter]
        constructor <;> linarith [hi.1,hi.2]
      have e : R.R l j i = R.rate l j x := by
        rw [R.rate_eq]
        apply R.same_rate l j (State.separated (med j).2 hy hi)
        · exact fun e => interior_window (coarse j e).1 hy hi
        · intro i'
          obtain ⟨k,hk,_,eq⟩ := cells l i'
          rw [eq]
          exact interior_window (fine k hk j).1 hy hi
      change (w' j).w i = g x * (s.r.t.hi j i-s.r.t.lo j i)
      rw [step j i,cuts.form hf i x hi,e]
      unfold g
      ring
    · intro x y hxy
      unfold g
      rw [loc x y (fun z hz => hxy z (mem_union_left _ hz)),
        R.on_marks l j (fun z hz => hxy z (mem_union_right _ hz))]

variable [Nonempty J]
inductive Prefix (P : Problem J) : ℕ → State J → Prop where
  | zero : Prefix P 0 P.start
  | more {n b} (prev : Prefix P n b) (s : Stage P b) {w'} (h : s.Failure w') :
    Prefix P (n+1) (s.r.after w' (s.failure h))

theorem Prefix.stored {n : ℕ} (h : Prefix P n b) : b.stored (n*P.knots) := by
  induction h with
  | zero => rw [zero_mul];exact P.initial_density
  | more _ s h ih => rw [Nat.succ_mul];exact s.compressed ih h

omit [DecidableEq J] in
theorem Problem.storage_size (P : Problem J) :
    P.envelope.Fits 105 ((P.budget * P.knots:ℕ):ℝ) := by
  have h2 := P.envelope.small (a := 2) (by norm_num) (by norm_num)
  have h := (P.envelope.unit.plus (h2.times P.ne_size)).plus
    (h2.times (P.dimensions.2.plus P.envelope.unit))
  unfold Problem.knots
  push_cast
  exact (P.rounds_size.up P.lift_base).times h

end FixedPoint
