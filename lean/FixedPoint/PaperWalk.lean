import FixedPoint.PaperLattice

noncomputable section
open Finset Real
namespace FixedPoint.One.Paper

variable {J : Type} [Fintype J] [Nonempty J] [DecidableEq J]
  (a : Plan) (o : Operator J)

/-- The prefix of the deterministic signed walk. Histories are in Prop. -/
inductive Moves : ℕ → Cloud J → ℕ → Prop where
  | start : Moves 0 (initial J) 0
  | tick {n c k} (before : Moves n c k) (μ : Law (Sign J × c.A))
    (balance : balanced o (a.time (n+1)) μ (pool a.h c))
    (basic : μ.Basic (fun i => residual o (a.time (n+1)) (pool a.h c i)))
    (optimal : ∀ ν, balanced o (a.time (n+1)) ν (pool a.h c) →
      μ.avg (a.prices c) ≤ ν.avg (a.prices c)) :
    Moves (n+1) (compact a.h c μ) (k+Fintype.card (Sign J × c.A))

structure Slot (n : ℕ) where
  c : Cloud J
  queries : ℕ
  moves : Moves a o n c queries
  bound : queries ≤ n*poolLimit (Fintype.card J)
  small : Fintype.card c.A ≤ Fintype.card J + 1
  grid : ∀ i, a.lattice (c.z i)
  radius : ∀ i, dist₁ (c.z i) 0 ≤ n*a.h
  balance : balanced o (a.time n) c.μ c.z
  value : potential a.η c.μ c.z ≤ n*a.β^2

def start : Slot a o 0 where
  c := initial J
  queries := 0
  moves := .start
  bound := by simp
  small := by simp [initial]
  grid _ _ := ⟨0,by simp [initial]⟩
  radius _ := by simp [initial,dist₁]
  balance j := by simp [residual,Plan.time,initial,Law.avg]
  value := by simp [potential,initial,M,Law.avg]


def tick {n} (hn : n < a.K) (s : Slot a o n)
    (hd : a.d = Fintype.card J) (ok : a.Safe o.tolerance) (L : BasicLP) :
    Slot a o (n+1) := by
  let T := a.time (n+1)
  let c := s.c
  let v := fun i => residual o T (pool a.h c i)
  have compare : ∃ w : Law (Sign J), balanced o T (joint w (fun _ => c.μ)) (pool a.h c) := by
    have h := a.sufficient hn ok
    rw [hd] at h
    obtain ⟨x,y,_⟩ := a.advance n
    obtain ⟨w,hw⟩ := feasible o a.step.1 c.μ c.z x y h s.balance
    exact ⟨w,fun j => (joint_avg _ _ _).trans (hw j)⟩
  let b := L.solve v (a.prices c) (by obtain ⟨w,hw⟩ := compare;exact ⟨_,hw⟩)
  let μ := b.val
  have hμ : balanced o T μ (pool a.h c) := b.property.1
  have card := b.property.2.1.card
  have hopt := b.property.2.2
  refine ⟨compact a.h c μ,s.queries+Fintype.card (Sign J × c.A),
    .tick s.moves μ hμ b.property.2.1 hopt,?_,card,fun i =>
      a.moved_lattice (s.grid i.val.2) i.val.1,?_,?_,?_⟩
  · rw [Nat.succ_mul,Fintype.card_prod,show Fintype.card (Sign J) =
      2*Fintype.card J by simp [Sign,mul_comm]]
    exact Nat.add_le_add s.bound (Nat.mul_le_mul_left _ s.small)
  · intro i
    change dist₁ (move a.h (c.z i.val.2) i.val.1) 0 ≤ _
    apply (triangle _ (c.z i.val.2) _).trans
    rw [moved a.step.1,Nat.cast_succ]
    linarith [show dist₁ (c.z i.val.2) 0 ≤ n*a.h from s.radius i.val.2]
  · exact fun j => (μ.sum_support (fun i => residual o T (pool a.h c i) j)).trans (hμ j)
  · obtain ⟨w,hw⟩ := compare
    have f : μ.avg (a.prices c) ≤ (joint w (fun _ => c.μ)).avg (a.prices c) := hopt _ hw
    rw [a.prices_eq c s.grid] at f
    have g := (linearization a.η a.h c μ).trans
      ((sub_le_sub f le_rfl).trans (shifted_loss a.beta.1 a.step.1 c w))
    apply (restrict_moment a.η μ (pool a.h c)).le.trans
    rw [Nat.cast_succ]
    linarith [show potential a.η c.μ c.z ≤ n*a.β^2 from s.value]

def walk (hd : a.d = Fintype.card J) (ok : a.Safe o.tolerance) (L : BasicLP) :
    (n : ℕ) → n ≤ a.K → Slot a o n
  | 0, _ => start a o
  | n+1, hn => tick a o hn (walk hd ok L n (by omega)) hd ok L

def homotopy (hd : a.d = Fintype.card J) (ok : a.Safe o.tolerance) (L : BasicLP) :=
  walk a o hd ok L a.K le_rfl

end FixedPoint.One.Paper
