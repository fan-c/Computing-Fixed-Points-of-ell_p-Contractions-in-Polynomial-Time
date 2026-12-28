import Machine.SimBasic

/-! The argument of PaperWalk.tick with the actual returned mass vector
in place of a previously chosen global LP selector. -/
noncomputable section
namespace FixedPoint.Online.Proof.CloudStep
open One One.Paper
variable {d n : ℕ} [NeZero d] {a : Plan} {o : Operator (Fin d)} (s : Slot a o n)

abbrev Atoms := Sign (Fin d) × s.c.A
def matrix (i : Atoms s) := One.Paper.residual o (a.time (n+1)) (One.pool a.h s.c i)

variable (hn : n < a.K) (hd : a.d = Fintype.card (Fin d)) (ok : a.Safe o.tolerance)

include hn hd ok
theorem comparison :
    ∃ w : Law (Sign (Fin d)), balanced o (a.time (n+1)) (joint w (fun _ => s.c.μ))
      (One.pool a.h s.c) := by
  have h := a.sufficient hn ok
  rw [hd] at h
  obtain ⟨x,y,_⟩ := a.advance n
  obtain ⟨w,hw⟩ := feasible o a.step.1 s.c.μ s.c.z x y h s.balance
  exact ⟨w,fun j => (joint_avg _ _ _).trans (hw j)⟩

theorem feasibleLP : ∃ μ, balancedLP (matrix s) μ := by
  obtain ⟨w,h⟩ := comparison s hn hd ok
  exact ⟨_,h⟩

variable {μ : Law (Atoms s)} {l : List ℚ}
  {order : Fin (Fintype.card (Atoms s)) ≃ Atoms s}

def received (hn : n < a.K) (hd : a.d = Fintype.card (Fin d)) (ok : a.Safe o.tolerance)
    (h : Solution l order (matrix s) (a.prices s.c) μ) :
    Slot a o (n+1) := by
  let T := a.time (n+1)
  let c := s.c
  have compare := comparison s hn hd ok
  have hμ : balanced o T μ (One.pool a.h c) := h.balance
  have card := h.basic.card
  have hopt := h.optimal
  refine ⟨compact a.h c μ,s.queries+Fintype.card (Sign (Fin d) × c.A),
    .tick s.moves μ hμ h.basic hopt,?_,card,fun i =>
      a.moved_lattice (s.grid i.val.2) i.val.1,?_,?_,?_⟩
  · rw [Nat.succ_mul,Fintype.card_prod,show Fintype.card (Sign (Fin d)) =
      2*Fintype.card (Fin d) by simp [Sign,mul_comm]]
    exact Nat.add_le_add s.bound (Nat.mul_le_mul_left _ s.small)
  · intro i
    change dist₁ (move a.h (c.z i.val.2) i.val.1) 0 ≤ _
    apply (triangle _ (c.z i.val.2) _).trans
    rw [moved a.step.1,Nat.cast_succ]
    linarith [show dist₁ (c.z i.val.2) 0 ≤ n*a.h from s.radius i.val.2]
  · exact fun j => (μ.sum_support (fun i => One.Paper.residual o T (One.pool a.h c i) j)).trans (hμ j)
  · obtain ⟨w,hw⟩ := compare
    have f : μ.avg (a.prices c) ≤ (joint w (fun _ => c.μ)).avg (a.prices c) := hopt _ hw
    rw [a.prices_eq c s.grid] at f
    have g := (linearization a.η a.h c μ).trans
      ((sub_le_sub f le_rfl).trans (shifted_loss a.beta.1 a.step.1 c w))
    apply (restrict_moment a.η μ (One.pool a.h c)).le.trans
    rw [Nat.cast_succ]
    linarith [show One.potential a.η c.μ c.z ≤ n*a.β^2 from s.value]


end FixedPoint.Online.Proof.CloudStep
