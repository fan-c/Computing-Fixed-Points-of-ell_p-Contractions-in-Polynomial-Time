import Machine.SimSpins

noncomputable section
namespace FixedPoint.Online.Proof.Games
open RatGame Dialog Check Online.Finite

def beginInner : List C := [
  send 0 (r "nf"),send 1 (r "fee"),
  times "v" (r "nf") (block [send (2+(r "v")) (-2),send (2+(r "nf")+(r "v")) 2])]
def fineHeader := 2+2*r "nf"
def extractPair : C := times "j" (r "d") (block [
    set "minus" 0,set "plus" 0,
    times "a" (r "numInner") (block [
      inc "minus" (ans (1+(r "a"))*lo 0 (at₂ "face" (r "a") (r "j"))),
      inc "plus" (ans (1+(r "a"))*hi 0 (at₂ "face" (r "a") (r "j")))]),
    put₃ "coef" (r "outer") (r "j") 0 (r "minus"),put₃ "coef" (r "outer") (r "j") 1 (r "plus")])

variable {S : Type} {p : Env S} [NeZero p.x.d]
  {P : Problem (Fin p.x.d)}
variable {s : Scale ((rounded P p.x.snap).p-1) (rounded P p.x.snap).z} {b : FixedPoint.State (Fin p.x.d)}
  {w : View b} {B : Board s} {k : Fin p.x.d → Fin s.N}

structure InnerLayout (w : View b) (B : Board s) (k : Fin p.x.d → Fin s.N)
    (input : Point S → Prop) (output : w.Witness s k → Point S → Prop) where
  records : Records (fine w B k) S
  trialParts : FineWork (p:=p) (P:=P) records
  prepare : ∀ a, input a → ∃ v l, Front p beginInner a v ∧ v.backend = a.backend ∧
    Opening (fine w B k) l ∧ Wire v fineHeader l ∧
    records [] (v.set "numInner" 0) ∧ val v.mem (r "limit") = p.K
  coefficients : ∀ ms a z, records ms a → Final (fine w B k) ms a.mem.reply z →
    ∃ v, Runs p extractPair a v ∧ v.backend = a.backend ∧ output (boundary w B k z) v

theorem inner {A : Memory (fine w B k) S} {input : Point S → Prop}
    {output : w.Witness s k → Point S → Prop} {a : Point S} {t : List Frame}
    (hp : (p.x.p:ℝ) = P.p) (he : (p.x.eps:ℝ) = P.ε) (maps : MapLaw P.F₀ p.o)
    (cap : Capacity p (fine w B k)) (law : Lawful p.o A) (wait : WhilePaused p A)
    (parts : InnerLayout (p:=p) (P:=P) w B k input output)
    (init : input a) (idle : A.idle a.backend) (hist : Good P.F₀ a)
    (done : ∀ y v, output y v → A.idle v.backend → Good P.F₀ v → Safe p t v) :
    Safe p (.exec innerGame::t) a := by
  obtain ⟨u,l,front,same,op,msg,save,lim⟩ := parts.prepare a init
  rw [← same] at idle
  obtain ⟨call,stored,legal,reply,size⟩ :=
    launch (R:=parts.records) cap law maps.trueMap idle (front.good maps.trueMap hist) op msg
      parts.trialParts.frame save lim
  have body : Body p A parts.records P.F₀ trial := trial_terminates hp he maps cap law wait parts.trialParts
  apply Safe.pre (ys:=Dialog.main Side.inner trial ++ [extractPair]) (front.append (.cons call .nil))
  refine start_game (ys:=[extractPair]) cap body stored legal reply size ?_
  rintro v z ⟨h,g,ms,r,s⟩
  obtain ⟨y,run,bk,result⟩ := parts.coefficients _ _ _ r s
  rw [← bk] at g
  exact .firstRun run (.skip (done _ _ result g (run.good maps.trueMap h)))

end FixedPoint.Online.Proof.Games
