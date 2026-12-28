import Machine.NumColumn

noncomputable section
namespace FixedPoint.Online.Proof.Walk
open One One.Paper Bits.Signed Tariff.Signed.Tape Cells Selection Bits Finset
variable {S : Type} {p : Env S} [NeZero p.x.d] {P : One.Input (Fin p.x.d)}
  {w : Fin p.x.d → Raw} {a v : Point S} {t level : ℕ}

variable {n : ℕ} {s : Layer (p:=p) P w n}
  {ord : s.c.A ≃ Fin (Fintype.card s.c.A)} {j : Sign (Fin p.x.d)}

/-- Discharge the complete signed expansion obligation, uniformly in
the services. All candidate and tangent tables are filled in the order
coordinate, direction, then source. -/
theorem rowMath (size : Fits (p:=p) P level) (eps : (p.x.eps:ℝ) = P.ε) : RowMath p P := by
  intro t w n s a stock hn slot
  obtain ⟨head,time,data⟩ := slot
  obtain ⟨ord,prior⟩ := orderRows (s:=s) data
  refine ⟨⟨current p t s ord,startRows size eps stock hn head.head prior time,?_,?_,?_,?_⟩⟩
  · intro b i h
    have f := (h b rfl).base
    exact ⟨f.head.dim,f.prior.size⟩
  · intro v l j pre name which
    rcases which with rfl|rfl
    · exact ((pre v rfl).carry (keys:=["moveCoord"])
        ((Same.refl _).set (by decide) _) (by decide)).store
    · exact ((pre v rfl).carry (keys:=["direction"])
        ((Same.refl _).set (by decide) _) (by decide)).store
  · intro i j k hi hj hk u coord dir h
    let key : CloudStep.Atoms s := ((⟨i,hi⟩,face.symm ⟨j,hj⟩),ord.symm ⟨k,hk⟩)
    have e : (face key.1.2).val = j := congrArg Fin.val (face.apply_symm_apply _)
    have m : (ord key.2).val = k := congrArg Fin.val (ord.apply_symm_apply _)
    have ix : (serial (p:=p) s ord key).val = (i*2+j)*Fintype.card s.c.A+k := by
      rw [serialAt,e,m]
    have st := (h u rfl).carry (keys:=["source"])
      (v:=u.set "source" k) ((Same.refl _).set (by decide) _) (by decide)
    obtain ⟨y,v,xs,tg,mk,msg,post⟩ := column size eps stock hn st
      (i:=key) coord (by rw [e];exact dir) (by rw [m];rfl) ix
    refine ⟨y,v,xs,key,tg,mk,msg,?_⟩
    intro b eq ans
    obtain ⟨o,run,state,c,d⟩ := post b eq ans
    rw [e] at d
    exact ⟨o,run,state,c,d⟩
  intro c h
  rw [← serialSize s] at h
  have stage := h c rfl
  let perm := (serial (p:=p) s ord).symm
  have entry (i : Fin (Fintype.card (CloudStep.Atoms s))) :
      Column (p:=p) c s (perm i) i.val := by
    have z := stage.done (perm i) (Fin.isLt _)
    rw [show serial (p:=p) s ord (perm i) = i from Equiv.apply_symm_apply _ _] at z
    exact z
  exact ⟨perm,⟨stage.base.head.stored,stage.base.time,stage.base.col,fun i => (entry i).row⟩,
    fun i j => ((entry i).bal j).1,fun i => (entry i).cost,
    fun i hi j hj => ((entry ⟨i,hi⟩).bal ⟨j,hj⟩).2,fun i hi => (entry ⟨i,hi⟩).fits⟩

end FixedPoint.Online.Proof.Walk
