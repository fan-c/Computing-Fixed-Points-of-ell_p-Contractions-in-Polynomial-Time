import Machine.SimIsolate

noncomputable section
namespace FixedPoint.Online.Proof.Isolate
open Walk One.Paper Bits.Signed
variable {S : Type} {p : Env S} [NeZero p.x.d] {P : One.Input (Fin p.x.d)}
  {w : Fin p.x.d → Raw} {t n m : ℕ} {a : Point S} {v : Point Unit}

theorem inward (h : StoredAxes p P t w a) : StoredAxes (localEnv p) P t w (erase a) := by
  obtain ⟨y,g,r⟩ := h
  exact ⟨erase y,⟨g.dim,g.accuracy,g.steps,g.gamma,g.spacing,g.ratio,g.factor,g.cutoff,
    g.digits,g.grid,g.mode,g.limit,g.axes⟩,r⟩

theorem outward (p : Env S) [NeZero p.x.d] {P : One.Input (Fin p.x.d)}
    {w : Fin p.x.d → Raw} (b : S) (h : StoredAxes (localEnv p) P t w v) :
    StoredAxes p P t w (fill v b) := by
  obtain ⟨y,g,r⟩ := h
  exact ⟨fill y b,⟨g.dim,g.accuracy,g.steps,g.gamma,g.spacing,g.ratio,g.factor,g.cutoff,
    g.digits,g.grid,g.mode,g.limit,g.axes⟩,r⟩

theorem cloud {s : Layer (p:=p) P w n} (h : (layout p P).slot t w n s a) :
    (layout (localEnv p) P).slot t w n s (erase a) := by
  obtain ⟨q,r,l,h,all⟩ := h
  exact ⟨inward q,r,l,⟨h.nodup,h.size,h.atRow⟩,all⟩

theorem liftSite (p : Env S) [NeZero p.x.d] {P : One.Input (Fin p.x.d)}
    {z : Fin p.x.d → ℝ} {xs : List ℚ} (b : S) (h : Site (localEnv p) P z v xs) :
    Site p P z (fill v b) xs :=
  ⟨h.len,h.logical,data b h.message⟩

theorem rows (p : Env S) [NeZero p.x.d] (P : One.Input (Fin p.x.d))
    (h : RowMath (localEnv p) P) : RowMath p P := by
  intro t w n s a stock time slot
  obtain ⟨q⟩ := h t w n s (erase a) stock time (cloud slot)
  refine ⟨q.R,?_,fun b i => q.shape (erase b) i,
    fun b i j => q.index (erase b) i j,?_,?_⟩
  · obtain ⟨b,y,d,g,init⟩ := q.prepare
    exact ⟨_,_,run p (a.set "stage" n) d,front p (fill b a.backend) g,init⟩
  · intro i j k hi hj hk u w1 w2 r
    obtain ⟨y,v,xs,key,before,ready,site,post⟩ := q.row _ _ _ hi hj hk (erase u) w1 w2 r
    refine ⟨_,_,xs,key,front p (u.set "source" k) before,front p (fill y u.backend) ready,
      liftSite p u.backend site,?_⟩
    intro b hv result
    obtain ⟨o,g,w⟩ := post (erase b) hv result
    exact ⟨_,front p b g,w⟩
  · intro c r
    obtain ⟨perm,⟨z,l,e,j⟩,rest⟩ := q.columns (erase c) r
    obtain ⟨y,g,fr⟩ := z
    exact ⟨perm,⟨⟨fill y c.backend,⟨g.dim,g.accuracy,g.steps,g.gamma,g.spacing,g.ratio,g.factor,
      g.cutoff,g.digits,g.grid,g.mode,g.limit,g.axes⟩,fr⟩,l,e,j⟩,rest⟩

def axes (p : Env S) [NeZero p.x.d] (P : One.Input (Fin p.x.d))
    (h : DensityMath (localEnv p) P) : DensityMath p P where
  box := h.box
  update := by
    intro i w g a stock z m
    obtain ⟨v,e,t⟩ := h.update _ _ _ (erase a) stock z m
    exact ⟨_,run p a e,outward p a.backend t⟩
  scan := by
    intro i w s a stock slot g order hold
    let ord : Ranks (erase a) _ g.c.A :=
      ⟨order.position,order.inject,order.bound,order.exact⟩
    obtain ⟨q⟩ := h.scan i w s (erase a) stock (cloud slot) ord hold
    refine ⟨q.R,?_,fun j hj u => q.tests j hj (erase u),fun j hj u => q.drop j hj (erase u),
      ?_,fun u => q.bounds (erase u)⟩
    · obtain ⟨v,z,rest⟩ := q.start
      exact ⟨_,front p a z,rest⟩
    intro j hj u r count k pos
    obtain ⟨v,x,init,past,msg,post⟩ := q.sample j hj (erase u) r count k pos
    refine ⟨_,x,front p (plusOne u j) init,past,liftSite p u.backend msg,?_⟩
    intro b frame reply
    obtain ⟨z,calcNorm,old,new,after⟩ := post (erase b) frame reply
    exact ⟨_,front p b calcNorm,old,⟨new.count,new.same,new.winner,new.row,
      new.saved,new.older⟩,after⟩

end FixedPoint.Online.Proof.Isolate
