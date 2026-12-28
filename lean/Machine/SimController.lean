import Machine.SimEmit

namespace FixedPoint.Online.Proof
namespace Walk
open One One.Paper Bits.Signed Tariff.Signed.Tape
variable {S : Type} {p : Env S} [NeZero p.x.d]
  {P : One.Input (Fin p.x.d)} {level : ℕ}

/-- Numerical frontier at the last candidate. The signed LP serializer,
decoder and support compactor are not hypotheses. -/
def Values (p : Env S) [NeZero p.x.d] (P : One.Input (Fin p.x.d)) :=
  let R := layout p P
  ∀ t w n z a, Stock P w t → n < (plan P).K → R.slot t w n z a →
    ∃ b c perm, Runs p Signed.denom (a.set "stage" n) b ∧ Runs p Signed.expand b c ∧
      R.work t w n z perm c ∧
      (∀ i j, (Cells.balance c i.val j.val:ℝ) = CloudStep.matrix z (perm i) j) ∧
      (∀ i, (Cells.price c i.val:ℝ) = (plan P).prices z.c (perm i)) ∧
      (∀ i, i < Fintype.card (CloudStep.Atoms z) → ∀ j, j < p.x.d →
        bitsOK p.W (Cells.balance c i j)) ∧
      ∀ i, i < Fintype.card (CloudStep.Atoms z) → bitsOK p.W (Cells.price c i)

theorem serialized (h : Fits (p:=p) P level) (values : Values p P) : CandidateRows p P := by
  intro t w n z a stock hn init
  obtain ⟨u,c,perm,denom,expand,work,bal,obj,matrix,price⟩ := values _ _ _ _ _ stock hn init
  obtain ⟨axes,time,col,positions⟩ := work
  let b := Tariff.Signed.capacity P
  let D := Bits.EndOne.band P (digits p.x) level
  have f := Tariff.Signed.fits P
  have num : Fintype.card (CloudStep.Atoms z) ≤ b.H := by
    change Fintype.card (Sign (Fin p.x.d) × z.c.A) ≤ b.H
    rw [Fintype.card_prod,show Fintype.card (Sign (Fin p.x.d)) =
      2*Fintype.card (Fin p.x.d) by simp [Sign,mul_comm]]
    exact (Nat.mul_le_mul_left _ z.small).trans f.pool
  have dim : p.x.d ≤ b.H := by
    have l := f.axes
    rw [Fintype.card_fin] at l
    unfold b;omega
  have room : b.H ≤ p.K := (messages b).1.trans ((le_max_left _ _).trans h.1)
  have wide := (D.base 32).trans ((le_max_right _ _).trans h.2)
  obtain ⟨v,front,m⟩ := Cells.emit (a:=c) (p:=p) col axes.d (num.trans room)
    (dim.trans room) (num.trans wide) (dim.trans wide) matrix price
  refine ⟨u,c,v,perm,denom,expand,front,
    ⟨axes.transfer m.stable.same,?_,m.stable.cols.trans col,?_⟩,Cells.columns m bal obj⟩
  · rw [m.stable.time];exact time
  intro i j
  have e : Cells.cand v i.val j.val = Cells.cand c i.val j.val :=
    m.stable.same "2/candidate" (by simp [Cells.Protected]) _ _
  rw [e];exact positions _ _

end Walk

theorem signedRegisters (level : ℕ) :
    ∃ k₀, ∀ k, k₀ ≤ k → ∀ (x : Input) [NeZero x.d] (P : One.Input (Fin x.d)),
      x.p = 1 → (x.eps:ℝ) = P.ε →
      ∀ (S : Type) (o : Service S), MapLaw P.F o → BasicLaw o →
      Walk.Values (configured k x o) P →
      Walk.LocalAxes (Walk.layout (configured k x o) P) →
      ∀ b,
      let N := ceiling x k
      let z := run x k o b
      Nonempty (Simulation N N x o b) ∧ Costs N N x z.1 ∧
      z.1.past.length ≤ (totalCost k).eval (inputSize x) ∧
      ∃ y, z.2 = .answer y ∧ y.length = x.d ∧ InCube (Check.vector x.d y) ∧
        One.dist₁ (P.F (Check.vector x.d y)) (Check.vector x.d y) ≤ P.ε := by
  obtain ⟨j,cap⟩ := ScaleUp.signed level
  refine ⟨j,?_⟩
  intro k hk x _ P hp he S o map law values axes b
  have u := (cap x P he).trans (larger hk)
  have size : Walk.Fits (p:=configured k x o) P level := ⟨u,u⟩
  have parts := Walk.localWalk size he (Walk.serialized size values)
  let sim := Walk.simulationOne parts axes law map size hp he b
  obtain ⟨y,returned⟩ := reaches (x:=x) (k:=k) map.trueMap sim
  obtain ⟨cost,_,res⟩ := signedOnline (x:=x) P hp he map.trueMap k b
  refine ⟨⟨sim⟩,cost,?_,y,returned,res y returned⟩
  rw [total_eq,← polynomial]
  exact cost.2.2.1

end FixedPoint.Online.Proof
