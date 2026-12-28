import Machine.SimNest

noncomputable section
namespace FixedPoint.Online.Proof.Walk
open One One.Paper Bits.Signed Tariff.Signed.Tape Cells Check
variable {S : Type} {p : Env S} [NeZero p.x.d] {P : One.Input (Fin p.x.d)}
  {level n t : ℕ} {w : Fin p.x.d → Raw}

def moveRows := times "j" (r "d") (put₂ "candidate" (r "col") (r "j")
  (Signed.old (r "source") (r "j")+eq (r "moveCoord") (r "j")*(2*(r "direction")-1)))
def startMove : List C := [set "remain" (r "remain"*r "factor"),set "col" 0]
def afterMove : List C := [Signed.residual,inc "col" 1]
def visitCode := block [moveRows,Signed.tangent,Signed.physical (r "col") "candidate",Signed.residual,inc "col" 1]

/-- This frontier mentions no service behavior. The relation R keeps
the partial balance and price arrays while the three counters advance.
The continuation must work for every state with the given heap and
the specified numerical vector, irrespective of its service history. -/
structure Expansion (s : Layer (p:=p) P w n) (a : Point S) where
  R : ℕ → Heap → Prop
  prepare : ∃ b y, Runs p Signed.denom (a.set "stage" n) b ∧
    Front p startMove b y ∧ R 0 y.mem.heap
  shape : ∀ (b : Point S) i, R i b.mem.heap →
    num b "d" = p.x.d ∧ num b "size" = Fintype.card s.c.A
  index : ∀ (v : Point S) l (j : ℕ), R l v.mem.heap → ∀ u, u = "moveCoord" ∨ u = "direction" →
    R l (v.set u j).mem.heap
  row : ∀ (i j k : ℕ), i < p.x.d → j < 2 → k < Fintype.card s.c.A →
    ∀ u : Point S, num u "moveCoord" = i → num u "direction" = j →
    R ((i*2+j)*Fintype.card s.c.A+k) u.mem.heap →
      ∃ y v xs, ∃ key : CloudStep.Atoms s,
        let z := One.Paper.physical (mode w) (One.pool (plan P).h s.c key)
        Front p [moveRows,Signed.tangent] (u.set "source" k) y ∧
        Front p (makeSite (r "col") "candidate") y v ∧ Site p P z v xs ∧
        ∀ b : Point S, b.mem.heap = v.mem.heap →
          vector p.x.d b.mem.reply = (device P p.x.snap).O z →
          ∃ o, Front p afterMove b o ∧ R ((i*2+j)*Fintype.card s.c.A+(k+1)) o.mem.heap ∧
            num o "moveCoord" = i ∧ num o "direction" = j
  columns : ∀ c : Point S, R (p.x.d*2*Fintype.card s.c.A) c.mem.heap →
    ∃ perm, (layout p P).work t w n s perm c ∧
      (∀ i j, (Cells.balance c i.val j.val:ℝ) = CloudStep.matrix s (perm i) j) ∧
      (∀ i, (Cells.price c i.val:ℝ) = (plan P).prices s.c (perm i)) ∧
      (∀ i, i < Fintype.card (CloudStep.Atoms s) → ∀ j, j < p.x.d →
        bitsOK p.W (Cells.balance c i j)) ∧
      ∀ i, i < Fintype.card (CloudStep.Atoms s) → bitsOK p.W (Cells.price c i)

def RowMath (p : Env S) [NeZero p.x.d] (P : One.Input (Fin p.x.d)) :=
  ∀ t w n s a, Stock P w t → n < (plan P).K → (layout p P).slot t w n s a →
    Nonempty (Expansion (p:=p) (t:=t) s a)

theorem values (h : Fits (p:=p) P level) (maps : MapLaw P.F p.o) (rows : RowMath p P) :
    Values p P := by
  intro t w n s a stock hn init
  obtain ⟨e⟩ := rows t w n s a stock hn init
  obtain ⟨b,y,den,start,seed⟩ := e.prepare
  have size := (covers h).1
  have two : 2 ≤ p.K := by have := NeZero.pos p.x.d;omega
  have len : Fintype.card s.c.A ≤ p.K := by
    have sm := s.small
    rw [Fintype.card_fin] at sm
    exact sm.trans size
  have body (i j k : ℕ) (hi : i < p.x.d) (hj : j < 2) (hk : k < Fintype.card s.c.A)
      (u : Point S) (u₁ : num u "moveCoord" = i) (u₂ : num u "direction" = j)
      (up : e.R ((i*2+j)*Fintype.card s.c.A+k) u.mem.heap) :
      ∃ o, Runs p visitCode (u.set "source" k) o ∧
        e.R ((i*2+j)*Fintype.card s.c.A+(k+1)) o.mem.heap ∧
        num o "moveCoord" = i ∧ num o "direction" = j := by
    obtain ⟨z,v,xs,key,tangent,wire,msg,post⟩ := e.row i j k hi hj hk u u₁ u₂ up
    obtain ⟨c,run,frame,answer,_⟩ := query h maps wire msg (physical_cube _ _)
    obtain ⟨o,after,stored⟩ := post c frame answer
    exact ⟨o,(tangent.append (.cons run after)).blockRun,stored⟩
  obtain ⟨c,all,ok⟩ := nested (c:=visitCode) (Nat.le_of_succ_le size) two len seed e.shape e.index body
  obtain ⟨perm,done⟩ := e.columns c ok
  exact ⟨b,c,perm,den,(start.append (.cons all .nil)).blockRun,done⟩

end FixedPoint.Online.Proof.Walk
