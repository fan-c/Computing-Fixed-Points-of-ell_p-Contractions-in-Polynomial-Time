import FixedPoint.ProfileCharges

/-! Array operations of a coarse response. The polynomial array is
indexed by label, axis and padded endpoint. -/
noncomputable section
open Finset
namespace FixedPoint
namespace Stage
open Ellipsoid
variable {J : Type} [Fintype J] [Nonempty J] [DecidableEq J]
  {P : Problem J} {b : State J} (s : Stage P b)

omit [DecidableEq J] in
theorem endpoint_slot (q : ∀ l, s.r.grid.Guess l) :
    (Scalar.endpoints s.r.grid q).ops ≤ 11*P.axes^4 := by
  refine (Scalar.endpoints_ops _ _).trans ?_
  have h : Fintype.card (Hyp J) ≤ P.axes := by
    rw [Fintype.card_prod,Fintype.card_bool,mul_comm];exact P.extents.2.2.1
  have d : Fintype.card J * Fintype.card (Fin s.r.ne) ≤ P.axes := by
    rw [Fintype.card_fin,s.fine];exact P.extents.2.2.2.1
  have f : 2+Scalar.polyOps s.r.grid.S ≤ 11*P.axes^2 := by
    have hs : s.r.grid.S ≤ P.axes := (scale P).2.1
    unfold Scalar.polyOps
    nlinarith [P.extents.1]
  rw [← Nat.mul_assoc (Fintype.card J)]
  exact (Nat.mul_le_mul h (Nat.mul_le_mul d f)).trans_eq (by ring)

omit [DecidableEq J] [Nonempty J] in
theorem pay_slot (c : J → Fin s.r.ne → ℝ) (z : Hyp J → J → Fin s.r.ne → ℝ) :
    (Scalar.payoffs s.r.grid c z).ops ≤ 9*P.axes^2 := by
  rw [Scalar.payoffs_ops,Fintype.card_fin,s.fine]
  have h : Fintype.card (Hyp J) ≤ P.axes := by
    rw [Fintype.card_prod,Fintype.card_bool,mul_comm];exact P.extents.2.2.1
  have u := P.extents.2.1
  have v := P.extents.2.2.2.1
  have a := P.extents.1
  exact (Nat.mul_le_mul h (show 5*(Fintype.card J*P.ne)+2*Fintype.card J+2 ≤
    9*P.axes by omega)).trans_eq (by ring)

theorem slope_slot (c : J → Fin s.r.ne → ℝ) (l : Hyp J) :
    (Scalar.slopes s.r.frame.labels.tag c (Frame.normal s.r.grid) l s.r.grid.S).ops ≤
      4*P.axes^3 := by
  refine (Scalar.slopes_ops _ _ _ _ _).trans ?_
  have hn := s.coarse_width.le.trans ((le_max_right _ _).trans P.extents.2.2.2.2.1)
  have he : Fintype.card (Fin s.r.ne) ≤ P.axes := by
    rw [Fintype.card_fin,s.fine];exact (scale P).2.2.1
  have hs : s.r.grid.S ≤ P.axes := (scale P).2.1
  have ha := P.extents.1
  exact (Nat.mul_le_mul hn (Nat.mul_le_mul he
    (show s.r.grid.S+3 ≤ 4*P.axes by omega))).trans_eq (by ring)

/-- A complete response slot. The terms count a dense cut, certificate,
polynomial values, label tests, row generation, fixed overhead and all
the sign iterations. The nested fine run has its own slots. -/
theorem coarse_slot (q : ∀ l, s.r.grid.Guess l) (c : J → Fin s.r.ne → ℝ) (l : Hyp J)
    (ξ : s.r.grid.Active → Hyp J → ℝ) (χ : Fin P.spins → s.r.grid.Active → Bool)
    (k : J → ℕ) (hk : ∀ j, k j < s.r.frame.ax.n j)
    (μ : Law (Fin s.K.N)) (xs rs : Fin s.K.N → J → ℝ) :
    let z := Scalar.endpoints s.r.grid q
    P.cutWork +
      (Scalar.certificate (s.r.frame.cell k hk).I s.r.grid.v μ xs rs).ops +
      z.ops + (Scalar.payoffs s.r.grid c z.val).ops +
      (Scalar.slopes s.r.frame.labels.tag c (Frame.normal s.r.grid) l s.r.grid.S).ops +
      16*P.axes^3 +
      (∑ i, ((Bang.ScanCost.flags s.r.grid.T ξ (χ i)).ops+2*P.axes)) ≤ P.coarseWork := by
  intro z
  have hm := s.certificate_slot k hk μ xs rs
  have he := s.endpoint_slot q
  have hp := s.pay_slot c z.val
  have hg := s.slope_slot c l
  have f : ∀ i, (Bang.ScanCost.flags s.r.grid.T ξ (χ i)).ops+2*P.axes ≤
      64*P.axes^4 := by
    intro i
    have := s.scan_slot ξ (χ i)
    have h : P.axes^1 ≤ P.axes^4 := pow_le_pow_right₀ P.extents.1 (by decide)
    rw [pow_one] at h
    omega
  have t := sum_le_sum (s := univ) fun i _ => f i
  rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at t
  have h₂ : P.axes^2 ≤ P.axes^4 := pow_le_pow_right₀ P.extents.1 (by decide)
  have h₃ : P.axes^3 ≤ P.axes^4 := pow_le_pow_right₀ P.extents.1 (by decide)
  rw [Problem.coarseWork,show 64*(P.spins+1)*P.axes^4 =
    P.spins*(64*P.axes^4)+64*P.axes^4 by ring]
  change z.ops ≤ _ at he
  omega

end Stage
end FixedPoint
