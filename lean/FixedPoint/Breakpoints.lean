import FixedPoint.Integral
import FixedPoint.Assemble

/-! A finite list of simultaneous one-coordinate cuts. Padding may create
empty intervals. Each cut introduces at most one new breakpoint per axis. -/
noncomputable section
open Finset
namespace FixedPoint
variable {J : Type} {b t : State J}

inductive Cuts (b : State J) : ℕ → State J → Prop where
  | start : Cuts b 0 b
  | step {n t} (h : Cuts b n t) (x : J → ℝ) : Cuts b (n+1) (t.splitAt x)

namespace Cuts
variable {n : ℕ}

theorem sub (h : Cuts b n t) : Nonempty (Subdivision b t) := by
  induction h with
  | start => exact ⟨⟨fun _ i => i,fun _ _ => le_rfl,fun _ _ => le_rfl,fun _ _ => rfl⟩⟩
  | @step n u _ x ih => exact ⟨ih.some.trans (u.subdivide x)⟩

theorem cdf (h : Cuts b n t) (j : J) (z : ℝ) : t.cdf j z = b.cdf j z := by
  induction h with
  | start => rfl
  | step _ _ ih => exact (State.split_cdf _ _ _ _).trans ih

theorem all (b : State J) (s : Finset (J → ℝ)) :
    ∃ t, Cuts b s.card t ∧ ∀ x ∈ s, ∀ j, t.separates j (x j) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨b,.start,by simp⟩
  | @insert x s hx ih =>
    obtain ⟨t,ht,h⟩ := ih
    rw [card_insert_of_notMem hx]
    refine ⟨t.splitAt x,.step ht x,?_⟩
    intro y hy j
    rcases mem_insert.mp hy with rfl|h'
    · exact t.split_separates _ _
    · exact State.preserved (t.subdivide x) (h y h' j)

theorem median (h : Cuts b n t) (j : J) (m : ℝ) (hm : b.cdf j m = 1/2)
    (sep : t.separates j m) (q : Bool) :
    (t.w j).avg (fun i => flag (side m (t.center.u j i) ≠ q)) = 1/2 := by
  have e := t.integrate j m sep
  rw [h.cdf,hm] at e
  cases q
  · have a : (fun i => flag (side m (t.center.u j i) ≠ false)) =
        fun i => 1-flag (t.center.u j i ≤ m) := by
      funext i
      rcases le_or_gt (t.center.u j i) m with h|h
      · simp [flag,side,h,not_lt.mpr h]
      · simp [flag,side,h,not_le.mpr h]
    rw [a,Law.sub,Law.const,← e];norm_num
  · simpa [side] using e.symm

end Cuts

def State.align (t : State J) (j : J) (B : ℝ) (C : Tile) := ¬C.last →
  t.separates j (C.c-B*C.h) ∧ t.separates j (C.c+B*C.h)

def State.integral (b : State J) (j : J) (B : ℝ) (C : Tile) := by
  classical exact if C.last then 0 else b.cdf j (C.c+B*C.h) - b.cdf j (C.c-B*C.h)

theorem Cuts.window {n : ℕ} (h : Cuts b n t) {j : J} {B : ℝ} (hb : 0 ≤ B) {C : Tile}
    (ha : t.align j B C) :
    (t.w j).avg (fun i => flag (C.W B (t.center.u j i))) = b.integral j B C := by
  classical
  unfold State.integral
  split
  · next hl =>
    have eq : (fun i => flag (C.W B (t.center.u j i))) = fun _ => (0:ℝ) :=
      funext fun i => flag_no (fun g => g.1 hl)
    rw [eq,Law.const]
  · next hl =>
    obtain ⟨l,r⟩ := ha hl
    rw [←h.cdf,←h.cdf,←t.interval j _ _ l r (by linarith [mul_nonneg hb C.pos.le])]
    congr 1
    funext i
    apply congrArg flag
    apply propext
    simp only [Tile.W,FixedPoint.window,not_false_eq_true,hl,true_and,abs_le]
    constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith

namespace Chain
variable {ok : Tile → Prop} {l r : ℝ} (c : Chain ok l r)

def retest (test : Tile → Prop) (h : ∀ i, i < c.n → test (c.tile i)) : Chain test l r :=
  ⟨c.n,c.pos,c.edge,c.tile,c.start,c.finish,h,c.lo,c.hi⟩

def borders (B : ℝ) : Finset ℝ := (range c.n).image (fun i => (c.tile i).c-B*(c.tile i).h) ∪
    (range c.n).image (fun i => (c.tile i).c+B*(c.tile i).h)

theorem number (B : ℝ) : (c.borders B).card ≤ c.n + c.n := by
  apply (card_union_le _ _).trans
  apply Nat.add_le_add <;> exact card_image_le.trans_eq (card_range _)

theorem aligned {j : J} {B : ℝ} (h : ∀ x ∈ c.borders B, t.separates j x)
    (i : ℕ) (hi : i < c.n) : t.align j B (c.tile i) := by
  intro _
  exact ⟨h _ (mem_union_left _ (mem_image_of_mem _ (mem_range.mpr hi))),
    h _ (mem_union_right _ (mem_image_of_mem _ (mem_range.mpr hi)))⟩
end Chain

end FixedPoint
