import Machine.SimBuffer

noncomputable section
namespace FixedPoint.Online.Proof.Walk
open One One.Paper Bits.Signed Tariff.Signed.Tape
open Cells (num cell FrameEq)
variable {S : Type} (p : Env S) [NeZero p.x.d] (P : One.Input (Fin p.x.d))
  {i n t : ℕ} {w : Fin p.x.d → Raw}

/-- Exact continuous piecewise density. Internal boundaries are actual
marks. Equality uses cumulative area, so endpoint heights are irrelevant. -/
def axisData (a : Point S) (i t : ℕ) (w : Raw) : Prop :=
  let edge := fun j => (cell a "2/edge" i j:ℝ)
  let ht := fun j => (cell a "2/u" i j:ℝ)
  (cell a "1/Z" i 0:ℝ) = w.Z ∧
  ∃ m : ℕ, cell a "1/m" i 0 = m ∧ 0 < m ∧ m ≤ 1+2*t ∧ edge 0 = 0 ∧ edge m = 1 ∧
    (∀ j, j < m → edge j < edge (j+1)) ∧
    (∀ j, 0 < j → j < m → edge j ∈ w.p.marks) ∧
    (∀ j, j < m → ∃ k : ℕ, k ≤ t ∧ ht j = 2^k) ∧
    ∀ x ∈ Set.Icc (0:ℝ) 1,
      (∑ j ∈ Finset.range m, ht j * max 0 (min x (edge (j+1))-edge j)) = w.Z*w.p.F x

structure Header (t : ℕ) (w : Fin p.x.d → Raw) (a : Point S) : Prop where
  dim : num a "d" = p.x.d
  accuracy : num a "eps" = p.x.eps
  steps : num a "steps" = (plan P).K
  gamma : (num a "gamma":ℝ) = γ P
  spacing : (num a "h":ℝ) = (plan P).h
  ratio : (num a "q":ℝ) = (plan P).q
  factor : (num a "factor":ℝ) = 1-(plan P).h/(2*(plan P).d)
  cutoff : (num a "cutoff":ℝ) = (plan P).ζ
  digits : num a "B" = (plan P).bits
  grid : num a "grid" = 2^(plan P).bits
  mode : num a "snap" = if p.x.snap then 1 else 0
  limit : num a "limit" = p.K
  axes : ∀ j : Fin p.x.d, axisData a j t (w j)

def StoredAxes (t : ℕ) (w : Fin p.x.d → Raw) (a : Point S) :=
  ∃ v, Header p P t w v ∧ FrameEq v.mem.heap a.mem.heap

def layout : Layout p P where
  axis := StoredAxes p P
  slot t w n z a := StoredAxes p P t w a ∧
    (num a "remain":ℝ) = 1-(plan P).time n ∧ Cells.Holds a (plan P).h z.c.μ z.c.z
  work t w n z perm u := StoredAxes p P t w u ∧
    (num u "remain":ℝ) = 1-(plan P).time (n+1) ∧
    num u "col" = Fintype.card (CloudStep.Atoms z) ∧ Positioned (p:=p) z perm u

variable {p P} {a : Point S} {level : ℕ}

theorem StoredAxes.d (h : StoredAxes p P t w a) : num a "d" = p.x.d := by
  obtain ⟨v,g,f⟩ := h
  exact (f "d" (by simp [Cells.Protected]) 0 0).trans g.dim

theorem StoredAxes.k (h : StoredAxes p P t w a) : num a "steps" = (plan P).K := by
  obtain ⟨v,g,f⟩ := h
  exact (f "steps" (by simp [Cells.Protected]) 0 0).trans g.steps

theorem StoredAxes.transfer {v : Point S} (h : StoredAxes p P t w a)
    (e : FrameEq a.mem.heap v.mem.heap) : StoredAxes p P t w v := by
  obtain ⟨b,g,f⟩ := h
  exact ⟨b,g,f.trans e⟩

/-- A remaining lemma for the signed candidate evaluations, tangent
prices and packet serialization. No control or LP postcondition. -/
def CandidateRows (p : Env S) [NeZero p.x.d] (P : One.Input (Fin p.x.d)) :=
  let R := layout p P
  ∀ t w n z a, Stock P w t → n < (plan P).K → R.slot t w n z a →
    ∃ b c u perm, Runs p Signed.denom (a.set "stage" n) b ∧ Runs p Signed.expand b c ∧
      Front p emitLP c u ∧ R.work t w n z perm u ∧
      Columns (payload (p:=p) z u) perm (CloudStep.matrix z) ((plan P).prices z.c)

theorem localWalk (h : Fits (p:=p) P level) (he : (p.x.eps:ℝ) = P.ε)
    (rows : CandidateRows p P) : LocalWalk (layout p P) where
  init := by
    intro t w a _ axes
    change StoredAxes p P t w a at axes
    obtain ⟨v,run,fr,n,m,s,z⟩ :=
      Cells.initializeRows t (Nat.le_of_succ_le (covers h).1) axes.d
    refine ⟨v,run,axes.transfer fr,?_,[()],⟨by simp,?_,?_⟩,?_⟩
    · simp [s,Plan.time]
    · simpa using n
    · rintro i k hi
      have u := (List.getElem?_eq_some_iff.mp hi).choose
      simp only [List.length_singleton,Nat.lt_one_iff] at u
      subst i
      refine ⟨?_,?_⟩
      · rw [m,Rat.cast_one];rfl
      · intro j
        rw [z j j.isLt,Rat.cast_zero,zero_mul];rfl
    · intro k;cases k;simp
  sizes := by
    intro t w n z a e
    obtain ⟨ax,_,l⟩ := e
    exact ⟨ax.k,ax.d,l.count⟩
  rows := by
    intro t w n z a stock hn hx
    obtain ⟨b,c,u,perm,d,e,f,g,h⟩ := rows t w n z a stock hn hx
    exact ⟨b,c,u,perm,d,e,f,g,g.2.2.1,g.1.d,h⟩
  compact := by
    intro t w n z perm u stock hn pre μ v reply
    obtain ⟨ax,time,col,positions⟩ := pre
    have ready : Cells.Buffer p v (plan P).h perm μ (One.pool (plan P).h z.c) :=
      buffer (a:=v) h he stock hn z ax.d col positions reply
    obtain ⟨b,run,fr,remain,table⟩ := Cells.compact ready
    refine ⟨b,run,ax.transfer fr,?_,table⟩
    rw [remain];exact time

end FixedPoint.Online.Proof.Walk
