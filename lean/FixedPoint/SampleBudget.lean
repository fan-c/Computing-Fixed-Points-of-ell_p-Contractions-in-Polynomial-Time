import FixedPoint.SplitBudget

/-! Scalar cost of a whole fine reply, including its dense cut, plus
the certificate array formed after recovery. -/
noncomputable section
namespace FixedPoint
open EAH Ellipsoid
namespace Stage

variable {J : Type} [Fintype J] [Nonempty J] {P : Problem J} {b : State J}
    (s : Stage P b)

omit [Nonempty J] in
theorem fine_width : Fintype.card (FineKeys J s.r.grid.S) = P.nf := by
  rw [fine_dimension]
  rfl

omit [Nonempty J] in
theorem coarse_width :
    Fintype.card (CoarseKeys J (Fin s.r.nc) s.r.grid.S) = P.outerDim := by
  rw [coarse_dimension,Fintype.card_fin,s.coarse]
  rfl

theorem scale (P : Problem J) : 2 ≤ P.axes ∧ P.S ≤ P.axes ∧ P.ne ≤ P.axes ∧ P.Nf ≤ P.axes ∧
    P.Nc ≤ P.axes ∧ P.outerDim + 1 ≤ P.axes := by
  have : 0 < Fintype.card J := Fintype.card_pos
  unfold Problem.axes Problem.cols pairVariables
  omega

theorem fit_fine {a : ℕ} (ha : 2 ≤ a) :
    32*a^3 + (6*a+2) + a*(a+10) + 16*a + 16 ≤ 64*a^3 := by
  have t := Nat.mul_le_mul_left a ha
  have u := Nat.mul_le_mul_left (a*a) ha
  nlinarith

theorem fine_slot [DecidableEq J] (k : J → ℕ) (hk : ∀ j, k j < s.r.frame.ax.n j) (q : FineGuess J)
    (e : Shape (FineKeys J s.r.grid.S)) (v : FineKeys J s.r.grid.S → ℝ) (x y r : J → ℝ) :
    let d := s.r.frame.cell k hk
    (Scalar.point d s.r.steps q).ops + ((Dense.cut e v).ops +
      (Scalar.evaluate P.γ P.p x y).ops +
      (Scalar.fineRow d.I s.r.grid.v d.fine s.r.grid.S x r).ops + 16*P.axes+16) ≤
      P.fineWork := by
  intro d
  refine le_trans (Nat.add_le_add_left ?_ _) (s.search_slot k hk q)
  have hn : Fintype.card (FineKeys J s.r.grid.S) ≤ P.axes := s.fine_width.le.trans
    ((le_max_left _ _).trans P.extents.2.2.2.2.1)
  have hd := P.extents.2.1
  have hs : s.r.grid.S ≤ P.axes := (scale P).2.1
  rw [Scalar.evaluate_ops]
  refine le_trans ?_ (fit_fine (scale P).1)
  have hc := Dense.cut_ops e v
  have hg := Scalar.fineRow_ops d.I s.r.grid.v d.fine s.r.grid.S x r
  gcongr
  · exact hc.trans (by gcongr)
  · exact hg.trans (by gcongr)

omit [Nonempty J] in
theorem certificate_slot (k : J → ℕ) (hk : ∀ j, k j < s.r.frame.ax.n j)
    (μ : Law (Fin s.K.N)) (xs rs : Fin s.K.N → J → ℝ) :
    (Scalar.certificate (s.r.frame.cell k hk).I s.r.grid.v μ xs rs).ops ≤ 7*P.axes^3 := by
  refine (Scalar.certificate_ops _ _ _ _ _).trans ?_
  rw [Fintype.card_fin,Fintype.card_fin,s.inner,s.fine]
  have hd := P.extents.2.1
  have he : P.ne ≤ P.axes := by unfold Problem.axes;omega
  have hf : P.Nf ≤ P.axes := by unfold Problem.axes;omega
  calc
    _ ≤ P.axes * (P.axes * (7*P.axes)) := by gcongr
    _ = _ := by ring

end Stage
end FixedPoint
