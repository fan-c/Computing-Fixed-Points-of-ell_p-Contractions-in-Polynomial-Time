import Machine.SimInner

noncomputable section
namespace FixedPoint.Online.Proof.Games
open RatGame Dialog Check Online.Finite
def beginOuter : List C := [
  send 0 (r "nc"),send 1 (r "fee"),
  times "u" (r "hyps") (times "j" (r "d") (times "c" (r "marks") (block [
    set "lower" (-2),set "higher" 2,
    onlyIf (eq (axis (r "u")) (r "j")) (.cond (sign (r "u"))
      (onlyIf (lt (upper (r "j") (r "c")) (med (r "j"))) (set "lower" (cap (r "j") (r "c"))))
      (onlyIf (lt (med (r "j")) (mark (r "j") (r "c"))) (set "higher" (-cap (r "j") (r "c"))))),
    put₃ "low" (r "u") (r "j") (r "c") (r "lower"),put₃ "high" (r "u") (r "j") (r "c") (r "higher"),
    times "f" (r "S") (block [
      set "offset" (Online.Finite.address (r "u") (r "j") (r "c") (r "f")),
      send (2+(r "offset")) (r "lower"),send (2+(r "nc")+(r "offset")) (r "higher")])])))]
def coarseHeader := 2+2*r "nc"
def packOuter : List C := [
  gradient,select,send 0 (offset (r "outer")),
  times "u" (r "hyps") (times "a" (r "linear") (send (1+(r "u")*(r "linear")+(r "a"))
    (eq (r "u") (label (r "outer"))*slope (r "outer") (r "a")))),
  inc "numOuter" 1]
def coarseLen := r "nc"+1
def outerBody := block [table,Online.Finite.bang,choose,innerGame,outerRow]

variable {S : Type} {p : Env S} [NeZero p.x.d]
  {P : Problem (Fin p.x.d)}
variable {s : Scale ((rounded P p.x.snap).p-1) (rounded P p.x.snap).z} {b : FixedPoint.State (Fin p.x.d)}
  {w : View b} {B : Board s} {k : Fin p.x.d → Fin s.N}

structure Sessions (p : Env S) [NeZero p.x.d] {P : Problem (Fin p.x.d)}
    {s : Scale ((rounded P p.x.snap).p-1) (rounded P p.x.snap).z}
    {b : FixedPoint.State (Fin p.x.d)} (w : View b) (B : Board s) where
  top : Memory (coarse w B) S
  nested : List (coarse w B).M → ((coarse w B).I → ℝ) →
    ∀ k, Memory (fine w B k) S
  reset : ∀ v, top.idle v
  legal : Lawful p.o top
  pause : ∀ ms q k v, top.waiting ms q v ↔ (nested ms q k).idle v
  inner : ∀ ms q k, Lawful p.o (nested ms q k)
  keep : ∀ ms q k, WhilePaused p (nested ms q k)

/-- Arithmetic positions in the outer GER, excluding all nested control. -/
structure OuterWork (R : Records (coarse w B) S) where
  tableAt : List (coarse w B).M → (View.Key s → ℝ) → Bang.Tracks (Interior s) S
  combined : List (coarse w B).M → (View.Key s → ℝ) → Bang.Tracks (Interior s) S
  picked : List (coarse w B).M → (View.Key s → ℝ) → (Fin p.x.d → Fin s.N) → Point S → Prop
  pair : List (coarse w B).M → (View.Key s → ℝ) →
    ∀ k, w.Witness s k → Point S → Prop
  frame : Local R
  data : ∀ ms a q, R ms a → Center (coarse w B) a.mem.reply q → ms.length < (coarse w B).N →
    ∃ v, Runs p table (a.set "outer" ms.length) v ∧ v.backend = a.backend ∧
      val v.mem (r "flips") = (Flip.flipBudget (Fintype.card (Hyp (Fin p.x.d))) (View.T s):ℚ) ∧
      tableAt ms q (fun _ => true) (v.set "again" 1)
  signs : ∀ ms q, Bang.Scan p (View.T s) (xi w s q) (tableAt ms q) (combined ms q)
  scan : ∀ ms q χ a, combined ms q χ a → (∀ e, ¬Flip.Eligible (View.T s) (xi w s q) χ e) →
    ∃ k v, Runs p choose a v ∧ v.backend = a.backend ∧ signChange w s q χ k ∧ picked ms q k v
  detail : ∀ ms q k, InnerLayout (p:=p) (P:=P) w B k (picked ms q k) (pair ms q k)
  emit : ∀ ms q k y a, pair ms q k y a →
    ∃ label v l, (∀ i, pairing y.c (w.table s q label) ≤ pairing y.c (w.table s q i)) ∧
      let m : w.Move s := ⟨label,k,y⟩
      Front p packOuter a v ∧ v.backend = a.backend ∧ R (ms++[(show (coarse w B).M from m)]) v ∧ Wire v coarseLen l ∧
        l.length = (coarse w B).n+1 ∧ (part l 0:ℝ) = (w.rows s).c m ∧
        (∀ i, (part l (1+i.val):ℝ) = (w.rows s).g m (B.outerOrder i)) ∧
        Bits.Short (B.D.W 13) ((w.rows s).c m) ∧ ∀ i, Bits.Short (B.D.W 13) ((w.rows s).g m i)

variable {R : Records (coarse w B) S}

theorem outer_body (hp : (p.x.p:ℝ) = P.p) (he : (p.x.eps:ℝ) = P.ε)
    (maps : MapLaw P.F₀ p.o) (cap : Capacity p (coarse w B)) (ok : View.Enough s)
    (svc : Sessions p (P:=P) w B) (parts : OuterWork (p:=p) (P:=P) R) :
    Body p svc.top R P.F₀ outerBody := by
  intro ms q a h t back
  obtain ⟨stored,hist,v,n,paused,_⟩ := h
  obtain ⟨u,tab,st,len,initial⟩ := parts.data ms a q stored v n
  have flips := B.fits.flips.trans ((messages B.size).1.trans cap.wire)
  obtain ⟨χ,f,run,st',settled,read⟩ :=
    Bang.bang (interior_size s) len flips initial (parts.signs ms q)
  obtain ⟨cell,y,select,st'',signs,ready⟩ := parts.scan ms q χ f read settled
  have cross := crossing w ok q v.inside χ settled cell signs
  have wait : (svc.nested ms q cell).idle y.backend :=
    (svc.pause _ _ _ _).mp (by rw [st'',st',st];exact paused)
  have legal := select.good maps.trueMap (run.good maps.trueMap
    (tab.good maps.trueMap (show Good P.F₀ (a.set "outer" ms.length) from hist)))
  apply Safe.firstRun tab
  apply Safe.firstRun run
  apply Safe.firstRun select
  apply Safe.cons
  refine inner hp he maps ⟨cap.wire,cap.word⟩ (svc.inner _ _ _) (svc.keep _ _ _)
    (parts.detail _ _ _) ready wait legal ?_
  intro result z pair idle past
  obtain ⟨label,v',l,best,pre,bk,save,wire,ln,c,g,i,j⟩ := parts.emit _ _ _ _ _ pair
  let m : w.Move s := ⟨label,cell,result⟩
  have row : Cut (coarse w B) q m l := ⟨ln,c,g,coarseGER w _ q result label cross best,i,j⟩
  apply Safe.cons
  exact Dialog.respond (R:=R) (ms:=ms) cap svc.legal maps.trueMap ((svc.pause _ _ _ _).mpr idle)
    past pre bk row wire parts.frame save (fun m b v h r => .skip (back m b v h r))

structure Start (R : Records (coarse w B) S) (a : Point S) : Prop where
  header : ∃ v l, Front p beginOuter a v ∧ Opening (coarse w B) l ∧ Wire v coarseHeader l ∧
    R [] (v.set "numOuter" 0) ∧ val v.mem (r "limit") = p.K

theorem outer {a : Point S} {t : List Frame}
    (hp : (p.x.p:ℝ) = P.p) (he : (p.x.eps:ℝ) = P.ε) (maps : MapLaw P.F₀ p.o)
    (cap : Capacity p (coarse w B)) (ok : View.Enough s)
    (svc : Sessions p (P:=P) w B) (parts : OuterWork (p:=p) (P:=P) R)
    (init : Start (p:=p) (P:=P) R a) (hist : Good P.F₀ a)
    (done : ∀ z u ms, R ms u → Good P.F₀ u → Final (coarse w B) ms u.mem.reply z → Safe p t u) :
    Safe p (.exec game::t) a := by
  obtain ⟨u,l,front,op,msg,save,lim⟩ := init.header
  obtain ⟨call,stored,legal,reply,size⟩ :=
    launch (R:=R) cap svc.legal maps.trueMap (svc.reset _) (front.good maps.trueMap hist) op msg
      parts.frame save lim
  have body : Body p svc.top R P.F₀ outerBody := outer_body hp he maps cap ok svc parts
  apply Safe.firstRun (front.append (.cons call .nil)).blockRun
  refine start_game (ys:=[]) cap body stored legal reply size ?_
  rintro v z ⟨h,_,ms,r,s⟩
  exact .skip (done _ _ _ r h s)

end FixedPoint.Online.Proof.Games
