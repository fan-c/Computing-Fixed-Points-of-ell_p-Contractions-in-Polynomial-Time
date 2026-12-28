import FixedPoint.OpRound

noncomputable section
open Finset
namespace FixedPoint.Tariff.Signed

open One One.Paper Can
variable {J : Type} [Fintype J] [Nonempty J] {P : Input J} {b : Size} {R S : Ports}

variable [DecidableEq J] (u : Review.Mode) (L : BasicLP)

def outer (f : Fits b P) {fuel t : ℕ} {w : J → Axis} (l : Live P w t)
    (e : t+fuel=rounds P) (a : Header P R) (d : Axes b w R) :
    let r := loop L (feedback P u) fuel t w l e
    Run b (External P u L) R (fuel*b.H^39) r.q (r.n*(plan P).K) (fun S => ∀ j, r.x j ∈ₚ S) := by
  induction fuel generalizing R t w with
  | zero => have := l.time;omega
  | succ fuel ih =>
    have firstPart := roundRun (L:=L) (u:=u) f a d
    let r := loop L (feedback P u) (fuel+1) t w l e
    have q : charge L (feedback P u) w ≤ r.q := by
      unfold r;rw [loop];split
      · exact le_rfl
      · exact Nat.le_add_right _ _
    have k : (plan P).K ≤ r.n*(plan P).K := by
      unfold r;rw [loop];split <;> simp [Nat.succ_mul]
    let c := b.H^37+fuel*b.H^39
    have bound : b.H^38+(c+1) ≤ (fuel+1)*b.H^39 := by
      rw [Nat.succ_mul]
      unfold c
      have v : b.H^38+b.H^37+1 ≤ b.H^39 := b.join 38 37
      omega
    refine Run.pad (k:=b.H^38+(c+1)) ?_ bound
    change Run b _ _ _ r.q (r.n*(plan P).K) _
    rw [← Nat.add_sub_of_le q,← Nat.add_sub_of_le k]
    refine firstPart.bind (c:=c+1) ?_
    intro S h y
    refine Run.inspect y.some ?_ ?_
    · intro ok
      unfold r
      rw [loop,dif_pos ok]
      simp only [Nat.sub_self,one_mul]
      exact Run.pad (Run.build (returnPoint f y ok))
        ((b.grow (by decide : 5 ≤ 37)).trans (Nat.le_add_right _ _))
    · intro no
      have fail : (game P u L w).missed := fun i => lt_of_not_ge fun e => no ⟨i,e⟩
      let rest := loop L (feedback P u) fuel (t+1) _ ((game P u L w).advance l fail) (by omega)
      unfold r
      rw [loop,dif_neg no]
      change Run b _ _ _ (charge L (feedback P u) w+rest.q-charge L (feedback P u) w)
        ((rest.n+1)*(plan P).K-(plan P).K) (fun S => ∀ j, rest.x j ∈ₚ S)
      rw [Nat.add_sub_cancel_left,Nat.succ_mul,Nat.add_sub_cancel]
      exact Run.table (rebuild f (d.mono h) l (game P u L w) y.points) fun _ g next =>
        ih ((game P u L w).advance l fail) (by omega) (a.mono (h.trans g)) next

def compute (P : Input J) :
    let r := One.Paper.solve L (feedback P u)
    Run (capacity P) (External P u L) (Ports.one P.ε) ((capacity P).H^46)
      r.q (r.n*(plan P).K) (fun S => ∀ j, r.x j ∈ₚ S) := by
  let b := capacity P
  have f := fits P
  have k := setup (R:=(Ports.one P.ε)) f ⟨rfl⟩
  have g := uniform (R:=(Ports.one P.ε)) f.dim
  refine Run.pad (Run.table (k.pair g) (n:=rounds P*b.H^39) ?_) ?_
  · intro S _ h
    exact outer u L f (uniformLive P) (Nat.zero_add _) h.1 h.2
  · have y : rounds P*b.H^39 ≤ b.H^40 := by
      rw [show 40=39+1 from rfl,pow_succ' b.H 39]
      exact Nat.mul_le_mul_right _ (by have := f.outer;unfold b;omega)
    exact (Nat.add_le_add_left y _).trans ((Nat.le_succ _).trans (b.join 45 40))

/-- Input is just the tolerance and finite dimension. Operation costs,
queries and basic LP solves on this same path, with the corresponding
ordinary LP inventory and the mathematical accuracy guarantee. -/
theorem operational (P : Input J) (O : Simplex.Solver) :
    let Y := Review.signedFeed P u
    let r := One.Paper.solve (fromSolver O) Y
    Nonempty (Run (capacity P) (External P u (fromSolver O)) (Ports.one P.ε) ((capacity P).H^46)
      r.q (r.n*(plan P).K) (fun S => ∀ j, r.x j ∈ₚ S)) ∧
    InCube r.x ∧ (∀ j, r.x j ∈ Q) ∧ dist₁ (P.F r.x) r.x ≤ P.ε ∧
    r.q ≤ rounds P*perRound P ∧
    ∃ l, Billed O Y (fun _ => Axis.start) r.n r.q r.x l ∧
      l.length = r.n*(plan P).K ∧ allFit (Fintype.card J) l ∧
      (l.map One.Paper.Batch.calls).sum ≤ rounds P*(plan P).K*(1+poolLimit (Fintype.card J)) := by
  intro Y r
  obtain ⟨x,a,e,_,s,q,_⟩ := One.Paper.headline (fromSolver O) Y
  obtain ⟨l,t,g,h,_⟩ := One.Paper.Trace.bill O Y r.trace
  exact ⟨⟨compute u (fromSolver O) P⟩,x,a,e,q,l,t,g,h,
    h.calls.trans (Nat.mul_le_mul_right _ (g.le.trans s))⟩

end FixedPoint.Tariff.Signed
