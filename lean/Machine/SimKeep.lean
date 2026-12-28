import Machine.SimHit

noncomputable section
namespace FixedPoint.Online.Proof.Walk
open One.Paper Bits.Signed Cells Check
variable {S : Type} {p : Env S} [NeZero p.x.d] {P : One.Input (Fin p.x.d)}
  {w : Fin p.x.d → Raw} {a u v : Point S} {i m : ℕ} {g : Bundle (p:=p) P w}
  {order : Ranks a m g.c.A} {k : g.c.A} {ys : List ℚ}

/-- The numeric threshold test really is the signed source test. -/
theorem threshold (he : (p.x.eps:ℝ) = P.ε)
    (dim : num v "d" = p.x.d) (eps : num v "eps" = p.x.eps)
    (grid : num v "grid" = 2^(plan P).bits)
    (norm : (num v "norm":ℝ) = One.dist₁ ((device P p.x.snap).feed.Y (g.x k)) (g.x k)) :
    val v.mem passes = 1 ↔ goodAt (p:=p) g k := by
  change (if num v "norm" ≤ num v "eps"/2+2*num v "d"/num v "grid" then (1:ℚ) else 0) = 1 ↔ _
  simp only [ite_eq_left_iff,zero_ne_one,imp_false,not_not]
  rw [dim,eps,grid,← Rat.cast_le (K:=ℝ),norm]
  push_cast
  rw [he]
  change _ ↔ _ ≤ P.ε/2+2*((plan P).d*(1/2:ℝ)^(plan P).bits)
  rw [show (plan P).d = (p.x.d:ℝ) by simp [plan],div_pow,one_pow]
  ring_nf

theorem HistoryAt.skipChoice (h : HistoryAt (p:=p) order i u)
    (pos : order.position k = i) (new : Updated u v i ys)
    (history : ∀ q ∈ u.past, q ∈ v.past)
    (ready : goodAt (p:=p) g k → num u "hit" = 1) :
    HistoryAt (p:=p) order (i+1) v := by
  refine ⟨by rw [new.count,h.count,order.plus _ k pos,Nat.cast_add,Nat.cast_one],
    by rw [new.same];exact h.hit,?_,?_⟩
  · intro j hj ok
    rw [new.same]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with less|eq
    · exact h.detects j less ok
    · obtain rfl := order.inject (eq.trans pos.symm)
      exact ready ok
  intro hit
  obtain ⟨j,lt,yes,winner,x,q,length,site,saved,live,packet⟩ := h.proof (new.same.symm.trans hit)
  exact ⟨j,Nat.lt_succ_of_lt lt,yes,new.winner.trans winner,x,q,length,site,
    new.older _ lt x saved,history q live,packet⟩

theorem HistoryAt.next (h : HistoryAt (p:=p) order i u)
    (pos : order.position k = i) (new : Updated u v i ys) (width : i ≤ p.W)
    (passed : val v.mem passes = 1 ↔ goodAt (p:=p) g k)
    (len : ys.length = p.x.d) (pt : vector p.x.d ys = g.x k)
    (history : ∀ q ∈ u.past, q ∈ v.past)
    (hit : ∃ q ∈ v.past, matchesAt (plan P).bits p.x.d p.x.snap ys q) :
    ∃ b, Runs p chooseRow v b ∧ (b = v ∨ b = record v i) ∧ HistoryAt (p:=p) order (i+1) b := by
  rcases h.hit with zero|one
  · by_cases yes : goodAt (p:=p) g k
    · obtain ⟨q,live,msg⟩ := hit
      refine ⟨_,choose (new.same.trans zero) (passed.mpr yes) new.row width,Or.inr rfl,
        ?_,Or.inr rfl,fun _ _ _ => rfl,?_⟩
      · change num v "kept" = _
        rw [new.count,h.count,order.plus _ k pos,Nat.cast_add,Nat.cast_one]
      intro _
      refine ⟨k,by omega,yes,?_,ys,q,len,pt,?_,live,msg⟩
      · rw [pos];rfl
      · rw [pos];exact new.saved
    · exact ⟨_,passBy (.inr (mt passed.mp yes)),Or.inl rfl,
        h.skipChoice pos new history (fun y => False.elim (yes y))⟩
  · exact ⟨_,passBy (.inl (new.same.trans one)),Or.inl rfl,
      h.skipChoice pos new history (fun _ => one)⟩

end FixedPoint.Online.Proof.Walk
