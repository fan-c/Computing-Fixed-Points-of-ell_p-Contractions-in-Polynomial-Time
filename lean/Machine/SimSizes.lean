import Machine.SimSlot

namespace FixedPoint.Online.Proof

def digits (x : Input) := 2*inputSize x+5

theorem repr_size (x : Input) :
    Bits.Short (digits x) x.p ∧ Bits.Short (digits x) x.eps := by
  have a := sized x 0
  simp only [ceiling,Nat.zero_add,pow_one] at a
  exact ⟨fromGuard a.2.1,fromGuard a.2.2⟩

/-- Envelope for matrix, opening and cut messages at either level.
Counts include the header. -/
def messageCap (b : Tariff.Size) := 2+b.H*(b.H+1)

theorem messages (b : Tariff.Size) :
    b.H ≤ messageCap b ∧ 2+2*b.H ≤ messageCap b := by
  have h : 2*b.H ≤ b.H*(b.H+1) :=
    Nat.mul_le_mul (by have := b.ample;omega) (Nat.le_succ _)
  unfold messageCap;omega

namespace Walk
open One One.Paper Bits.Signed Tariff.Signed.Tape CloudStep
variable {S : Type} {p : Env S} [NeZero p.x.d] {n t : ℕ}
  {w : Fin p.x.d → Raw} (P : One.Input (Fin p.x.d))
  (r : ℕ)

noncomputable def bound := max (messageCap (Tariff.Signed.capacity P))
  ((Bits.EndOne.band P (digits p.x) r).W 32)

def Fits := bound (p:=p) P r ≤ p.K ∧ bound (p:=p) P r ≤ p.W

variable {P r}

theorem covers (h : Fits (p:=p) P r) :
    p.x.d+1 ≤ p.K ∧ rounds P ≤ p.K ∧ (plan P).K ≤ p.K ∧
    (plan P).bits ≤ p.W ∧ spanBits P ≤ p.W := by
  have f := Tariff.Signed.fits P
  let b := Tariff.Signed.capacity P
  let D := Bits.EndOne.band P (digits p.x) r
  have u := (messages b).1.trans ((le_max_left _ _).trans h.1)
  have v : D.W 32 ≤ p.W := (le_max_right _ _).trans h.2
  have m := (D.base 32).trans v
  have y : seedSize P ≤ p.W := (Nat.le_add_left _ (digits p.x)).trans
    (Bits.seed.trans ((D.mono (by decide : 0 ≤ 32)).trans v))
  unfold seedSize at y
  have q := f.precision
  have o := f.outer
  have l := f.limit
  have a := f.axes
  rw [Fintype.card_fin] at a
  change b.H ≤ p.W at m
  unfold b at m u
  omega

noncomputable abbrev Oper (P : One.Input (Fin p.x.d)) (w : Fin p.x.d → Raw) :=
  transformed (device P p.x.snap).feed (mode w)

theorem lp {a : Point S} {e : E} {l : List ℚ}
    (law : BasicLaw p.o) (h : Fits (p:=p) P r) (he : (p.x.eps:ℝ) = P.ε)
    (stock : Stock P w t) (hn : n < (plan P).K)
    (s : Slot (plan P) (Oper (p:=p) P w) n)
    {perm : Fin (Fintype.card (CloudStep.Atoms s)) ≃ CloudStep.Atoms s}
    (packet : Columns l perm (matrix s) ((plan P).prices s.c))
    (len : ⌊val a.mem e⌋₊ = 2+Fintype.card (CloudStep.Atoms s)*(p.x.d+1))
    (wire : data a.mem l.length = l) :
    let u := a.atCall p ⟨.basic,l⟩
    Runs p (.call .basic e) a u ∧ ∃ μ, Solution u.mem.reply perm (matrix s)
        ((plan P).prices s.c) μ := by
  let b := Tariff.Signed.capacity P
  let D := Bits.EndOne.band P (digits p.x) r
  have f := Tariff.Signed.fits P
  have num : Fintype.card (CloudStep.Atoms s) ≤ b.H := by
    change Fintype.card (Sign (Fin p.x.d) × s.c.A) ≤ b.H
    rw [Fintype.card_prod,show Fintype.card (Sign (Fin p.x.d)) =
      2*Fintype.card (Fin p.x.d) by simp [Sign,mul_comm]]
    exact (Nat.mul_le_mul_left _ s.small).trans f.pool
  have d : p.x.d ≤ b.H := by
    have l := f.axes
    rw [Fintype.card_fin] at l
    unfold b;omega
  have wide : seedSize P ≤ D.W 0 := (Nat.le_add_left _ (digits p.x)).trans Bits.seed
  have eps := (repr_size p.x).2
  rw [he] at eps
  have y := eps.up (show digits p.x ≤ D.W 0 from (Nat.le_add_right _ _).trans Bits.seed)
  have i : Bits.fits (Tariff.Ports.one P.ε) (D.W 0) := fun v => v.down.symm ▸ y
  have head := Bits.setupBound (D:=D) (Tariff.Signed.setup f (R:=Tariff.Ports.one P.ε) ⟨rfl⟩)
    i (by decide)
  have m := Tariff.Signed.Tape.matrix f wide stock head (rounded f p.x.snap) hn s
  exact basic_step (b:=b) (s:=Bits.EndOne.size P (digits p.x)) (r:=r) law packet
    (feasibleLP s hn rfl (device P p.x.snap).feed.safe) num d m
    ((D.mono (by decide : 5 ≤ 32)).trans ((le_max_right _ _).trans h.2))
    ((le_max_left _ _).trans h.1) len wire

end Walk
end FixedPoint.Online.Proof
