import FixedPoint.Materialize

/-! Accumulated cost of all profile passes. Each failed pass pays for
scoring the retained law. The successful pass has no scoring work. -/
noncomputable section
namespace FixedPoint
open EAH
variable {J : Type} [Fintype J] [Nonempty J] [DecidableEq J]
  {P : Problem J} {b : State J} {n : ℕ}

theorem Stage.More.scores_bound {s : Stage P b} (m : Stage.More P b s n) :
    m.scoreOps ≤ 24*P.axes^5 := by
  obtain ⟨B,hb,R,small,e⟩ := m.scoreCost
  have h := Stage.scale P
  have hd := P.extents.2.1
  have hn := P.extents.2.2.2.2.1
  have k := s.coarse_width.le.trans ((le_max_right _ _).trans hn)
  have g : Fintype.card (Fin s.r.ne) ≤ P.axes := by rw [Fintype.card_fin,s.fine];exact h.2.2.1
  have u : Fintype.card B ≤ P.axes := small.trans h.2.2.2.2.2
  have hs : s.r.grid.S ≤ P.axes := h.2.1
  have z := Round.block_bound P.extents.1 k u g hd hs
  have t := Scalar.table_ops fun l => (R.blockScore_ops s.r.frame.labels l).trans z
  have hl : Fintype.card (Hyp J) ≤ P.axes := by
    rw [Fintype.card_prod,Fintype.card_bool,mul_comm]
    exact P.extents.2.2.1
  rw [← e]
  exact t.trans ((Nat.mul_le_mul_right _ hl).trans_eq (by ring))

def Problem.postWork (P : Problem J) := 40*P.axes^5

omit [DecidableEq J] in
theorem Store.complete_slot (m : Store P b n) (h : n ≤ P.budget)
    {k : ℕ} (hk : k ≤ 24*P.axes^5) :
    m.prepareOps + m.splitOps + k + P.postWork ≤ P.profileWork := by
  have big : 4 ≤ P.axes := by
    have d : 0 < Fintype.card J := Fintype.card_pos
    have e := P.ne_pos
    unfold Problem.axes
    omega
  have e := Nat.mul_le_mul_right (P.axes^5) big
  have f := Nat.mul_le_mul_right (P.axes^3) (Nat.pow_le_pow_left big 3)
  have a := m.prepare_bound h
  have z := m.split_bound h
  unfold Problem.postWork Problem.profileWork
  nlinarith

namespace Resident
variable (O : Oracle) (P : Problem J) (prepare : ∀ {b : State J} {n}, Store P b n → Stage P b)

theorem loop_charge (fuel : ℕ) (b : State J) (i : ℕ) (m : Store P b i)
    (h : ¬ Failures P b fuel) (hi : i+fuel ≤ P.budget) :
    let r := loop O P prepare fuel b i m h
    r.profileCharge + r.rounds * P.postWork ≤ r.rounds * P.profileWork := by
  induction fuel generalizing b i with
  | zero => exact False.elim (h (.empty b))
  | succ f ih =>
    rw [loop]
    dsimp only
    cases hv : (Stage.playStored O m (prepare m)).val with
    | inl x =>
      rcases x with ⟨x,q,hx,acc⟩
      simpa only [one_mul,add_zero] using m.complete_slot (by omega) (Nat.zero_le _)
    | inr y =>
      have cost := y.scores_bound
      rcases y with ⟨w,fail,mem,charge,hc⟩
      have t := ih _ _ mem (fun rest => h (.more _ ((prepare m).failure fail) rest)) (by omega)
      have e := m.complete_slot (by omega) (show charge ≤ 24*P.axes^5 from cost)
      dsimp only at t ⊢
      rw [Nat.succ_mul,Nat.succ_mul]
      omega

end Resident

theorem finite_profile_charge (O : Oracle) (P : Problem J) :
    let r := finiteRun O P
    r.profileCharge + r.rounds * P.postWork ≤ r.rounds * P.profileWork :=
  Resident.loop_charge O P (fun a => a.plan) P.budget P.start 0 (Store.start P)
    (no_full_failure P) (by omega)

end FixedPoint
