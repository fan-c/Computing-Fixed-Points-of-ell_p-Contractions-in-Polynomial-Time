import Machine.NumPacket

noncomputable section
namespace FixedPoint.Online.Proof.Walk
open One One.Paper Bits.Signed Tariff.Signed.Tape Cells Selection Bits CloudStep
variable {S : Type} {p : Env S} [NeZero p.x.d] {P : One.Input (Fin p.x.d)}
  {w : Fin p.x.d → Raw} {a v : Point S} {t level : ℕ}

variable {n : ℕ}

theorem baseRegisters (level : ℕ) (eps : (p.x.eps:ℝ) = P.ε) :
    Packed (scaleD p P level) 1 (Tariff.Signed.Header P) := by
  let D := scaleD p P level
  have e := (repr_size p.x).2
  rw [eps] at e
  have y := e.up (show digits p.x ≤ D.W 0 from (Nat.le_add_right _ _).trans Bits.seed)
  have i : Bits.fits (Tariff.Ports.one P.ε) (D.W 0) := fun v => v.down.symm ▸ y
  exact Bits.setupBound (D:=D)
    (Tariff.Signed.setup (Tariff.Signed.fits P) (R:=Tariff.Ports.one P.ε) ⟨rfl⟩)
    i (by decide)

theorem baseRatio (level : ℕ) (eps : (p.x.eps:ℝ) = P.ε) :
    Short ((scaleD p P level).W 1) (plan P).q :=
  (baseRegisters level eps _ (Bits.includeIn le_rfl)).some.ratio.down

theorem baseScale (level : ℕ) (eps : (p.x.eps:ℝ) = P.ε) :
    Short ((scaleD p P level).W 1) (γ P) :=
  (baseRegisters level eps _ (Bits.includeIn le_rfl)).some.scale.down

theorem atomLimit (s : Layer (p:=p) P w n) :
    Fintype.card (CloudStep.Atoms s) ≤ (Tariff.Signed.capacity P).H := by
  change Fintype.card (Sign (Fin p.x.d) × s.c.A) ≤ _
  rw [Fintype.card_prod,show Fintype.card (Sign (Fin p.x.d)) =
    2*Fintype.card (Fin p.x.d) by simp [Sign,mul_comm]]
  exact (Nat.mul_le_mul_left _ s.small).trans (Tariff.Signed.fits P).pool

theorem cloudLimit (s : Layer (p:=p) P w n) :
    Fintype.card s.c.A ≤ (Tariff.Signed.capacity P).H := by
  have d := (Tariff.Signed.fits P).axes
  have c := s.small
  omega

theorem inCloud (s : Layer (p:=p) P w n) (hn : n ≤ (plan P).K) (i : s.c.A) :
    dist₁ (s.c.z i) 0 ≤ (plan P).K*(plan P).h :=
  (s.radius i).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn) (plan P).step.1.le)

theorem inPool (s : Layer (p:=p) P w n) (hn : n < (plan P).K) (i : CloudStep.Atoms s) :
    dist₁ (One.pool (plan P).h s.c i) 0 ≤ (plan P).K*(plan P).h := by
  refine (triangle _ (s.c.z i.2) _).trans ?_
  rw [One.pool,moved (plan P).step.1]
  have r := mul_le_mul_of_nonneg_right (show (n:ℝ)+1 ≤ (plan P).K by exact_mod_cast hn)
    (plan P).step.1.le
  linarith [s.radius i.2]

/-- A compressed cloud is still basic on its current support.
This does not require that the oracle chose any particular optimum. -/
theorem basicAfter {d : ℕ} [NeZero d] {A : Plan} {O : Operator (Fin d)}
    {c : Cloud (Fin d)} {k : ℕ} (h : Moves A O n c k) :
    (∀ i, c.μ.w i = 1) ∨ c.μ.Basic (fun i => One.Paper.residual O (A.time n) (c.z i)) := by
  cases h with
  | start => exact .inl fun _ => rfl
  | tick _ μ _ base _ =>
    right
    let f : μ.onSupport.Support → μ.Support := fun i => i.val
    exact (show LinearIndependent ℝ _ from base).comp f Subtype.val_injective

theorem currentWidth (level : ℕ) (eps : (p.x.eps:ℝ) = P.ε) (s : Layer (p:=p) P w n)
    (hn : n ≤ (plan P).K) (stock : Stock P w t) (i : s.c.A) (j : Fin p.x.d) :
    Short ((scaleD p P level).W 4) (One.Paper.residual (Oper (p:=p) P w)
      ((plan P).time n) (s.c.z i) j) := by
  let D := scaleD p P level
  let b := Tariff.Signed.capacity P
  have f := Tariff.Signed.fits P
  have wide : seedSize P ≤ D.W 0 := seedBound p P level
  have loc (k) : Short (D.W 3) (physical (mode w) (s.c.z i) k) :=
    (locationBound stock (s.grid i) k).up ((show spanBits P ≤ D.W 0 by
      unfold seedSize at wide;omega).trans (D.mono (by decide)))
  have g := Tariff.Signed.singleRow (R:=frame (D.W 3)) (b:=b) (u:=.grid p.x.snap) (n:=n)
    (baseRegisters level eps _ (Bits.includeIn (D.mono (by decide : 1 ≤ 3)))).some
    (stock.chart f wide _ (Bits.includeIn (D.mono (by decide : 2 ≤ 3)))).some
    (hn.trans (Nat.le_of_succ_le f.limit)) (s.c.z i)
    (fun k => ⟨(Tariff.Signed.Tape.length (s.grid i) (inCloud s hn i) k).up
      (wide.trans (D.mono (by decide)))⟩)
    (fun k => ⟨loc k⟩) (fun k => ⟨(rounded f p.x.snap _ (physical_cube _ _) k).up (D.base _)⟩) j
  exact (Bits.scalar g (Bits.bounded _) (D.base _)).up
    ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.succ_le_succ
      (b.grow (by decide : 16 ≤ 104))) 2)).trans (D.table 3))

theorem massWidth (level : ℕ) (eps : (p.x.eps:ℝ) = P.ε) (s : Layer (p:=p) P w n)
    (hn : n ≤ (plan P).K) (stock : Stock P w t) (i : s.c.A) :
    Short ((scaleD p P level).W 5) (s.c.μ.w i) := by
  rcases basicAfter s.moves with single|basic
  · rw [single];exact Bits.one.up (Nat.zero_le _)
  exact Bits.cramer_size (Tariff.Signed.capacity P) (Bits.EndOne.size P (digits p.x)) level
    _ s.c.μ (cloudLimit s) (Tariff.Signed.fits P).dim basic s.balance
    (currentWidth level eps s hn stock) i

end FixedPoint.Online.Proof.Walk
