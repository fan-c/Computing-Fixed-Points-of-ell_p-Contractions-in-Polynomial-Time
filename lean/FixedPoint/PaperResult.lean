import FixedPoint.PaperRational

noncomputable section
open Finset Real
namespace FixedPoint.One.Paper

variable {J : Type} [Fintype J] [Nonempty J] [DecidableEq J] {P : Input J}
  (L : BasicLP) (Y : Feed P)

variable {w : J → Axis}

theorem play_points (hw : ∀ j, (w j).Rational) (i : (play L Y w).c.A) (j : J) :
    (play L Y w).x i j ∈ Q :=
  rational_x hw ((play L Y w).grid i) j

theorem Trace.rational {n q x} (r : Trace L Y w n q x) (hw : ∀ j, (w j).Rational) :
    ∀ j, x j ∈ Q := by
  induction r with
  | done i h => exact play_points L Y hw i
  | @next w n q x fail _ ih =>
    exact ih fun j => (hw j).update (play_points L Y hw _ j) (play_points L Y hw _ j)

theorem headline :
    let a := solve L Y
    InCube a.x ∧ (∀ j, a.x j ∈ Q) ∧ dist₁ (P.F a.x) a.x ≤ P.ε ∧
    a.n ≤ 3 * Fintype.card J * (plan P).Λ + 1 ∧
    a.n*(plan P).K ≤ rounds P*(plan P).K ∧ a.q ≤ rounds P*perRound P ∧
    (plan P).bits ≤ 4 + (plan P).K + (plan P).K + (plan P).Λ := by
  intro a
  obtain ⟨c,r,t,l,q⟩ := endpoint L Y
  exact ⟨c,Trace.rational L Y a.trace (fun _ => ⟨by simp [Axis.start],fun _ k => k⟩),
    r,t.trans (rounds_bound P),l,q,(plan P).bits_bound⟩

end FixedPoint.One.Paper
