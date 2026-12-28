import RationalLP.Faces

noncomputable section
namespace PolyOracle.LP
open Finset


variable {I J : Type} [Fintype I] [Fintype J] {c : I → ℚ} {V : I → J → ℚ} {s : Finset I}

structure Chosen (c : I → ℚ) (V : I → J → ℚ) (s : Finset I) (b : ℚ) where
  w : I → ℚ
  law : Law I
  read : ∀ i, (w i:ℝ) = law.w i
  zero : ∀ j, law.avg (fun i => (V i j:ℝ)) = 0
  basic : law.Basic (fun i j => (V i j:ℝ))
  priceEq : price c law = b
  best : ∀ μ, eligible V s μ → price c law ≤ price c μ
  face : ∀ i, 0 < law.w i → i ∈ s
  tests : ℕ

def recover [DecidableEq I] (L : Solver) (is : List I) (all : ∀ i, i ∈ is)
    (a : Minimum c V s) : Chosen c V s a.value :=
  let r := sweep L c V a.value is s
  have h := swept L is (show meets c V a.value s from ⟨a.law,a.ok,a.atVal.le⟩)
  match L I J c V r.1 with
  | .empty fail _ => False.elim (by obtain ⟨μ,p,_⟩ := h.2.2.1;exact fail μ p)
  | .opt u =>
    have valid : eligible V s u.law := ⟨u.ok.1,fun i p => h.2.1 (u.ok.2 i p)⟩
    have e : price c u.law = a.value := by
      obtain ⟨μ,p,z⟩ := h.2.2.1
      exact le_antisymm (u.atVal.trans_le ((u.best μ p).trans z)) (a.best _ valid)
    ⟨u.w,u.law,u.read,u.ok.1,minimal_basic u.ok e.le all h.2.2.2,e,
      fun μ p => e.trans_le (a.best μ p),valid.2,r.2⟩

theorem recover_calls [DecidableEq I] (L : Solver) (is : List I) (all : ∀ i, i ∈ is)
    (a : Minimum c V s) :
    (recover L is all a).tests + 2 = is.length + 2 := by
  have h := swept L is (show meets c V a.value s from ⟨a.law,a.ok,a.atVal.le⟩)
  unfold recover
  dsimp only
  split
  · next f _ _ => obtain ⟨μ,p,_⟩ := h.2.2.1; exact (f μ p).elim
  · exact congrArg (· + 2) h.1

open Bits

theorem chosen_width {b : ℚ} {w : ℕ} (u : Chosen c V s b)
    (small : ∀ i j, Short w (V i j)) :
    Fintype.card u.law.Support ≤ Fintype.card J + 1 ∧
    ∀ i, Short (2*volumeBits (Fintype.card u.law.Support)
      (gramCost (Fintype.card J) w)) (u.w i) := by
  refine ⟨u.basic.card,fun i => ?_⟩
  rw [u.read]
  exact vertex _ u.law u.basic u.zero small i

theorem value_width [DecidableEq I] (L : Solver) (a : Minimum c V s) {w z : ℕ}
    (small : ∀ i j, Short w (V i j)) (cost : ∀ i, Short z (c i)) :
    ∃ k ≤ Fintype.card J + 1,
      Short (Fintype.card I*(2*volumeBits k (gramCost (Fintype.card J) w)+z+1)) a.value := by
  let u := recover L (univ : Finset I).toList (by simp) a
  obtain ⟨h,r⟩ := chosen_width u small
  refine ⟨_,h,?_⟩
  rw [← u.priceEq]
  unfold price Law.avg
  rw [← card_univ]
  apply Short.sum
  intro i _
  rw [← u.read]
  exact (r i).mul (cost i)

structure Refutation {I J : Type} [Fintype I] [Fintype J]
    (c : I → ℚ) (V : I → J → ℚ) where
  w : I → ℚ
  law : Law I
  read : ∀ i, (w i : ℝ) = law.w i
  zero : ∀ j, law.avg (fun i => (V i j : ℝ)) = 0
  basic : law.Basic (fun i j => (V i j : ℝ))
  neg : law.avg (fun i => (c i:ℝ)) < 0

inductive Alternative {I J : Type} [Fintype I] [Fintype J]
    (c : I → ℚ) (V : I → J → ℚ) where
  | yes (feasible : ∃ x, ∀ i, 0 ≤ eval c V x i)
  | no (a : Refutation c V)


def alternative [DecidableEq I] (L : Solver) (c : I → ℚ) (V : I → J → ℚ)
    (is : List I) (all : ∀ i, i ∈ is) : Alternative c V :=
  match L I J c V univ with
  | .empty _ h => .yes (by simpa using h)
  | .opt a =>
    if h : a.value < 0 then
      let y := recover L is all a
      .no ⟨y.w,y.law,y.read,y.zero,y.basic,y.priceEq.trans_lt (by exact_mod_cast h)⟩
    else
      .yes (by
        obtain ⟨x,g⟩ := a.dual
        exact ⟨x,fun i => (show (0:ℝ) ≤ a.value by exact_mod_cast le_of_not_gt h).trans
          (g i (mem_univ _))⟩)

end PolyOracle.LP
