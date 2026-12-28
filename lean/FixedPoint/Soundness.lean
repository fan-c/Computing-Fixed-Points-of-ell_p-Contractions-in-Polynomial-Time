import FixedPoint.Round

/-! Main verification theorem for a record of the algorithm. A failed round
may have different endpoint sets, hypotheses, boxes, cuts and queried points.
The record contains no unproved assertion of convergence or localization. -/
noncomputable section
namespace FixedPoint
variable {J A : Type} [Fintype J] [Nonempty J] [DecidableEq J] [Fintype A]
  {P : Problem J} {a : Atoms J A} {w w' : J → Law A}

/-- The unnormalized rewards and actual linear update on atom masses. -/
def Next (w w' : J → Law A) (R : J → A → ℝ) :=
  ∀ j u, (w' j).w u = (w j).w u * (1 + R j u/2) / (1 + (w j).avg (R j)/2)

omit [Nonempty J] [DecidableEq J] in
theorem Next.eq {R : J → A → ℝ} {N : (J → A) → Prop} (h : Next w w' R)
    (hR : Valid w N R) : w' = update hR := by
  funext j
  have eq : (w' j).w = (update hR j).w := funext (h j)
  exact (show ∀ x y : Law A, x.w = y.w → x = y from by
    intro x y
    cases x; cases y; simp) _ _ eq

inductive Failed (P : Problem J) (a : Atoms J A) (w w' : J → Law A) : Prop
  | round {X B E : Type} [Fintype X] [Fintype B] [Fintype E] [DecidableEq E]
      (g : Grid P a w E) (r : Round g X B) (l : Hyp J)
      (chosen : r.good l) (step : Next w w' (r.R l))

omit [DecidableEq J] in
theorem Failed.progress (h : Failed P a w w') {s : J → ℝ} (hs : InCube s)
    (fix : P.F s = s) :
    ∃ R, ∃ hR : Valid w (fun y => P.close s (a.point y)) R, w' = update hR := by
  cases h with
  | round g r l chosen step =>
    have hv := r.valid chosen hs fix
    exact ⟨r.R l, hv, step.eq hv⟩

def Problem.budget (P : Problem J) := Tmw (Fintype.card J) P.ρ

/-- A legal round either accepts a query with the discounted residual test
or produces a trace of the two EAH calls and a multiplicative update. -/
def LegalRound (P : Problem J) (a : Atoms J A) (w w' : J → Law A) :
    Option (J → ℝ) → Prop
  | none => Failed P a w w'
  | some x => InCube x ∧ P.accept x

/-- A finite common refinement is used only to analyze the step functions.
The sole initial condition concerns the measure of the clipped neighborhood.
No step can see the fixed point in its input. -/
theorem run_soundness (P : Problem J) (a : Atoms J A) (w : ℕ → J → Law A)
    (out : ℕ → Option (J → ℝ))
    (init : ∀ s, InCube s → P.F s = s →
      ∀ j, P.ρ ≤ (w 0 j).avg (fun u => flag (|a.u j u - s j| ≤ P.ρ)))
    (run : ∀ t < P.budget, (∀ i < t, out i = none) →
      LegalRound P a (w t) (w (t+1)) (out t)) :
    ∃ t < P.budget, ∃ x, out t = some x ∧ InCube x ∧ dp P.p (P.F₀ x) x ≤ P.ε := by
  obtain ⟨s,hs,fix⟩ := P.fixed_point
  have start := initial_mass (w 0) (fun j u => |a.u j u - s j| ≤ P.ρ)
    P.rho_pos.le (init s hs fix)
  let N := fun y => P.close s (a.point y)
  by_contra! noResult
  have bad : ∀ t < P.budget, out t = none ∧ Failed P a (w t) (w (t+1)) := by
    intro t
    induction t using Nat.strong_induction_on with
    | h t ih =>
      intro ht
      have h := run t ht (fun i hi => (ih i hi (hi.trans ht)).1)
      cases ho : out t with
      | none => rw [ho] at h; exact ⟨rfl, h⟩
      | some x =>
        rw [ho] at h
        change InCube x ∧ P.accept x at h
        exact ((noResult t ht x ho h.1).not_ge (P.accepted h.1 h.2)).elim
  obtain ⟨t,ht,h⟩ := terminate w N P.rho_pos start
    (fun t => t < P.budget) (fun t ht => (bad t ht).2.progress hs fix)
  exact h ht

end FixedPoint
