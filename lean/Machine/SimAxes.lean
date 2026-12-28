import Machine.SimScan

noncomputable section
namespace FixedPoint.Online.Proof.Walk
open One.Paper Bits.Signed Tariff.Signed.Tape Cells
variable {S : Type} {p : Env S} [NeZero p.x.d] {P : One.Input (Fin p.x.d)}
  {w : Fin p.x.d → Raw} {a : Point S} {t level : ℕ}

theorem StoredAxes.cut (h : StoredAxes p P t w a) :
    (num a "cutoff":ℝ) = (plan P).ζ := by
  obtain ⟨v,regs,frame⟩ := h
  rw [show num a "cutoff" = num v "cutoff" from frame _ (by simp [Protected]) _ _]
  exact regs.cutoff

/-- The remaining signed arithmetic is confined to call-free
instruction fragments. Extrema may be stored in any representation
which suffices to prove the stated exact density update. -/
structure DensityMath (p : Env S) [NeZero p.x.d] (P : One.Input (Fin p.x.d)) where
  box : ℕ → ∀ w, Bundle (p:=p) P w → Heap → Prop
  scan : ∀ i w (s : Last (p:=p) P w) a, Stock P w i → (layout p P).slot i w (plan P).K s a →
    let g := screenedGroup (p:=p) s
    ∀ order : Ranks a (Fintype.card s.c.A) g.c.A,
      (∀ k (j : Fin p.x.d), (Cells.old a (order.position k) j.val:ℝ)*(plan P).h = g.c.z k j) →
      Nonempty (ScanMath (p:=p) (g:=g) order (box i w g))
  update : ∀ i w g (a : Point S), Stock P w i → box i w g a.mem.heap → g.missed →
    ∃ v, Runs p Signed.doubleIntervals a v ∧ StoredAxes p P (i+1) (next w g.box) v

def axes (he : (p.x.eps:ℝ) = P.ε) (size : Fits (p:=p) P level)
    (eq : p.K = p.W) (extra : Init.Params.reserve p.x (plan P).K ≤ p.W)
    (maps : MapLaw P.F p.o) (math : DensityMath p P) :
    LocalAxes (layout p P) where
  boxed i w g v := math.box i w g v.mem.heap
  setup := Init.setup he size eq extra
  inspect := by
    intro i w s a stock slot
    have ax : StoredAxes p P i w a := slot.1
    obtain ⟨order,regs⟩ := trimmed s ax.cut slot.2.2
    obtain ⟨work⟩ := math.scan i w s a stock slot order regs
    have room : Fintype.card s.c.A ≤ p.K := by
      have sm := s.small
      rw [Fintype.card_fin] at sm
      exact sm.trans (covers size).1
    exact wholeScreen he size maps work room (eq ▸ room)
  update := math.update

def signedSimulation (hp : p.x.p = 1) (he : (p.x.eps:ℝ) = P.ε) (size : Fits (p:=p) P level)
    (eq : p.K = p.W) (extra : Init.Params.reserve p.x (plan P).K ≤ p.W)
    (maps : MapLaw P.F p.o) (lp : BasicLaw p.o) (rows : RowMath p P) (math : DensityMath p P)
    (b : S) : Simulation p.K p.W p.x p.o b :=
  simulationOne (localWalk size he (serialized size (values size maps rows)))
    (axes he size eq extra maps math) lp maps size hp he b

end FixedPoint.Online.Proof.Walk
