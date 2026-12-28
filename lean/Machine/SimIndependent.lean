import Machine.SimLaboratory

noncomputable section
namespace FixedPoint.Online.Proof.Isolate
open Games Dialog RatGame
variable {S : Type} (p : Env S) [NeZero p.x.d] (P : Problem (Fin p.x.d))
  {s : Scale ((rounded P p.x.snap).p-1) (rounded P p.x.snap).z}
  {b : FixedPoint.State (Fin p.x.d)} {w : View b} {B : Board s} {k : Fin p.x.d → Fin s.N}

def fineMath {R : Records (fine w B k) Unit}
    (h : FineWork (p:=localEnv p) (P:=P) R) :
    FineWork (p:=p) (P:=P) (w:=w) (k:=k) (B:=B) (fun l a => R l (erase a)) where
  atSite ms q a := h.atSite ms q (erase a)
  evaluated ms q a := h.evaluated ms q (erase a)
  frame := fun {ms a b} z e => @h.frame ms (erase a) (erase b) z e
  build := by
    intro ms a q z l n
    obtain ⟨v,y,g,_,site,msg,rest⟩ := h.build ms (erase a) q z l n
    exact ⟨_,y,front p (a.set "inner" ms.length) g,rfl,site,data a.backend msg,rest⟩
  evaluate := by
    intro ms v q y a site l z f r
    obtain ⟨u,g,_,past,done,saved⟩ := h.evaluate ms (erase v) q y (erase a) site l z f r
    exact ⟨_,front p a g,rfl,past,
      ⟨done.dim,done.values,done.score,done.threshold⟩,saved⟩
  form := by
    intro ms q u z miss
    obtain ⟨v,l,g,_,more,msg,rest⟩ := h.form ms q (erase u) z miss
    exact ⟨_,l,front p u g,rfl,more,data u.backend msg,rest⟩

def innerMath {input : Point Unit → Prop} {output : w.Witness s k → Point Unit → Prop}
    (h : InnerLayout (p:=localEnv p) (P:=P) w B k input output) :
    InnerLayout (p:=p) (P:=P) w B k (fun a => input (erase a)) (fun i a => output i (erase a)) where
  records ms a := h.records ms (erase a)
  trialParts := fineMath p P h.trialParts
  prepare := by
    intro a z
    obtain ⟨v,l,g,_,op,msg,init,lim⟩ := h.prepare (erase a) z
    exact ⟨_,l,front p a g,rfl,op,data a.backend msg,init,lim⟩
  coefficients := by
    intro ms a z r valid
    obtain ⟨v,g,_,out⟩ := h.coefficients ms (erase a) z r valid
    exact ⟨_,run p a g,rfl,out⟩

def outerMath {R : Records (coarse w B) Unit}
    (h : OuterWork (p:=localEnv p) (P:=P) R) :
    OuterWork (p:=p) (P:=P) (w:=w) (B:=B) (fun l a => R l (erase a)) where
  tableAt ms q χ a := h.tableAt ms q χ (erase a)
  combined ms q χ a := h.combined ms q χ (erase a)
  picked ms q k a := h.picked ms q k (erase a)
  pair ms q k y a := h.pair ms q k y (erase a)
  frame := fun {ms a b} z e => @h.frame ms (erase a) (erase b) z e
  data := by
    intro ms a q z l n
    obtain ⟨v,g,_,f,r⟩ := h.data ms (erase a) q z l n
    exact ⟨_,run p (a.set "outer" ms.length) g,rfl,f,r⟩
  signs := by
    intro ms q i hi χ a z l
    obtain ⟨u,g,_,more⟩ := h.signs ms q i hi χ (erase a) z l
    exact ⟨_,run p (a.set "spin" i) g,rfl,more⟩
  scan := by
    intro ms q χ a z stable
    obtain ⟨cell,u,g,_,signs,ready⟩ := h.scan ms q χ (erase a) z stable
    exact ⟨cell,_,run p a g,rfl,signs,ready⟩
  detail ms q k := innerMath p P (h.detail ms q k)
  emit := by
    intro ms q k y a z
    obtain ⟨label,v,l,best,g,_,r,msg,rest⟩ := h.emit ms q k y (erase a) z
    exact ⟨label,_,l,best,front p a g,rfl,r,data a.backend msg,rest⟩

def game {level : ℕ} {ord : Orders (rounded P p.x.snap)}
    (h : LocalGame (localEnv p) P level ord) : LocalGame p P level ord where
  axes n z a := h.axes n z (erase a)
  tables n z ms a := h.tables n z ms (erase a)
  posterior n z y a := h.posterior n z y (erase a)
  setup := by
    intro b
    obtain ⟨u,v,g,prep,n,init⟩ := h.setup ()
    exact ⟨_,_,run p (seed p b) g,run p (fill u b) prep,n,init⟩
  partition := by
    intro n z a hn ready ax
    obtain ⟨u,v,g,prep,⟨m,l,op,msg,head,init,num⟩⟩ := h.partition n z (erase a) hn ready ax
    refine ⟨_,_,run p (a.set "epoch" ((rounded P p.x.snap).rounds-(n+1):ℕ)) g,
      run p (fill u a.backend) prep,?_⟩
    exact ⟨_,l,front p (fill v a.backend) op,msg,data a.backend head,init,num⟩
  rows n z t r := outerMath p P (h.rows n z t r)
  select := by
    intro n z ms a c r valid
    obtain ⟨u,l,first,guard,ok,post⟩ := (h.select n z ms (erase a) c r valid).searched
    refine ⟨_,l,front p a first,guard,ok,?_⟩
    intro pick
    obtain ⟨v,g,d,after⟩ := post pick
    exact ⟨_,front p (fill u a.backend) g,d,after⟩
  reward := by
    intro n z y a hn r pre
    obtain ⟨v,g,after⟩ := h.reward n z y (erase a) hn r pre
    exact ⟨_,run p a g,after⟩

end FixedPoint.Online.Proof.Isolate
