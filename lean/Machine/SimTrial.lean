import Machine.SimArena

noncomputable section
namespace FixedPoint.Online.Proof.Games
open RatGame Dialog Check Online.Finite
def find : List C := [
  send 0 (r "B"),
  times "j" (r "d") (block [
    cell (intervalL (r "j")) (intervalR (r "j")),findPoint,
    sendPoint ((r "j")+1) (at₁ "point" (r "j"))])]
def measure : List C := [
  set "score" 0,
  times "j" (r "d") (block [
    put "G" (r "j") ((1-(r "gamma"))*ans (r "j")-at₁ "point" (r "j")),
    set "abs" (mag (at₁ "G" (r "j"))),power (r "abs"),inc "score" ((r "abs")*(r "pw"))]),
  power ((r "eps")/2),set "threshold" ((r "eps")/2*(r "pw")),
  onlyIf (lt 0 (r "frac")) (set "threshold" (3*(r "threshold")/4))]
def packFine : List C := [
  send 0 0,
  times "j" (r "d") (block [
    set "perp" 0,set "g" (at₁ "G" (r "j")),
    onlyIf (eq (at₁ "point" (r "j")) (intervalL (r "j"))) (set "perp" (lo 0 (r "g"))),
    onlyIf (eq (at₁ "point" (r "j")) (intervalR (r "j"))) (set "perp" (hi 0 (r "g"))),
    put₂ "face" (r "inner") (r "j") (r "perp"),
    times "f" (r "S") (send (1+(r "j")*(r "S")+(r "f")) (((r "g")-(r "perp"))*at₂ "lambda" (r "j") (r "f")))]),
  inc "numInner" 1]
def queryLen := r "d"+1
def scoreTest := le (r "score") (r "threshold")
def outputPoint := onlyIf scoreTest (copyOut Source.finite.read)
def fineLen := r "nf"+1
def trial := block [innerQuery,Online.Finite.accept,innerRow]

variable {S : Type} {p : Env S} [NeZero p.x.d]
  {P : Problem (Fin p.x.d)}
variable {s : Scale ((rounded P p.x.snap).p-1) (rounded P p.x.snap).z} {b : FixedPoint.State (Fin p.x.d)}
  {w : View b} {B : Board s} {k : Fin p.x.d → Fin s.N}
variable {A : Memory (fine w B k) S} {R : Records (fine w B k) S}

structure EvalData (q : Inner.Key s.shape → ℝ) (y : List ℚ) (a : Point S) : Prop where
  dim : val a.mem (r "d") = p.x.d
  values : Source.finite.on a.mem y
  score : (val a.mem (r "score"):ℝ) = ∑ j, (rounded P p.x.snap).score |(rounded P p.x.snap).residual (point s w k q) j|
  threshold : (val a.mem (r "threshold"):ℝ) =
    (if (rounded P p.x.snap).p-1 = (⌊(rounded P p.x.snap).p-1⌋₊:ℝ) then (1:ℝ) else 3/4) * (rounded P p.x.snap).score ((rounded P p.x.snap).ε/2)

theorem score_exact {q : Inner.Key s.shape → ℝ} {y : List ℚ} {a : Point S}
    (cal : EvalData (p:=p) (P:=P) (w:=w) (k:=k) q y a) :
    val a.mem scoreTest = 1 ↔ (rounded P p.x.snap).test (point s w k q) := by
  change (if val a.mem (r "score") ≤ val a.mem (r "threshold") then (1:ℚ) else 0) = 1 ↔ _
  have h : val a.mem (r "score") ≤ val a.mem (r "threshold") ↔ (rounded P p.x.snap).test (point s w k q) := by
    rw [← Rat.cast_le (K:=ℝ),cal.score,cal.threshold];rfl
  simp [h]

/-- Local numerical goals at the map boundary. The row is required
only on rejection. Its nonpositive value is proved from the actual
interpolation response in fineGER. -/
structure FineWork (R : Records (fine w B k) S) where
  atSite : List (fine w B k).M → ((fine w B k).I → ℝ) → Point S → Prop
  evaluated : List (fine w B k).M → ((fine w B k).I → ℝ) → Point S → Prop
  frame : Local R
  build : ∀ ms a q, R ms a → Center (fine w B k) a.mem.reply q → ms.length < (fine w B k).N →
    ∃ v y, Front p find (a.set "inner" ms.length) v ∧ v.backend = a.backend ∧
      atSite ms q v ∧ Wire v queryLen (mapMsg (rounded P p.x.snap).bits p.x.snap y).data ∧
      y.length = p.x.d ∧ vector p.x.d y = point s w k q ∧
      ∀ j, Bits.Short (B.D.W 8) (point s w k q j)
  evaluate : ∀ ms v q (y : List ℚ) (a : Point S), atSite ms q v → y.length = p.x.d → vector p.x.d y = point s w k q →
    a.mem.heap = v.mem.heap → vector p.x.d a.mem.reply = (rounded P p.x.snap).O (point s w k q) →
    ∃ u, Front p measure a u ∧ u.backend = a.backend ∧ u.past = a.past ∧
      EvalData (p:=p) (P:=P) (w:=w) (k:=k) q y u ∧ evaluated ms q u
  form : ∀ ms q u, evaluated ms q u → ∀ miss : ¬ (rounded P p.x.snap).test (point s w k q),
    let m := sample w B k q miss
    ∃ v l, Front p packFine u v ∧ v.backend = u.backend ∧
      R (ms++[m]) v ∧ Wire v fineLen l ∧ l.length = (fine w B k).n + 1 ∧
      (part l 0:ℝ) = (fine w B k).U.c m ∧ (∀ i, (part l (1+i.val):ℝ) = (fine w B k).U.g m ((fine w B k).order i)) ∧
      Bits.Short (B.D.W 10) ((fine w B k).U.c m) ∧ ∀ i, Bits.Short (B.D.W 10) ((fine w B k).U.g m i)

def WhilePaused (p : Env S) {gg : Game} (A : Memory gg S) :=
  ∀ ms q b, A.waiting ms q b → ∀ (n : ℕ) (y : List ℚ), y.length = p.x.d →
    InCube (vector p.x.d y) →
    A.waiting ms q (p.o b (mapMsg n p.x.snap y)).2

theorem trial_terminates (hp : (p.x.p:ℝ) = P.p) (he : (p.x.eps:ℝ) = P.ε)
    (maps : MapLaw P.F₀ p.o) (cap : Capacity p (fine w B k)) (law : Lawful p.o A)
    (wait : WhilePaused p A) (localWork : FineWork (p:=p) (P:=P) R) :
    Body p A R P.F₀ trial := by
  intro ms q a h t back
  obtain ⟨stored,hist,v,n,paused,_⟩ := h
  obtain ⟨u,y,build,same,pre,msg,len,id,words⟩ := localWork.build ms a q stored v n
  have pos : InCube (vector p.x.d y) := id.symm ▸ cube w k q
  have dim := B.fits.d
  rw [Fintype.card_fin] at dim
  have room : p.x.d+1 ≤ p.K := by
    have h : 2+2*B.size.H ≤ p.K := (messages B.size).2.trans cap.wire
    omega
  have fit := (Nat.le_of_succ_le B.fits.bits).trans ((B.D.base 32).trans cap.word)
  have lng : (mapMsg (rounded P p.x.snap).bits p.x.snap y).data.length = p.x.d+1 := by
    cases hv : p.x.snap <;> simp [mapMsg,copy,len]
  have step := map_step maps P.self len pos room fit (msg.count.trans lng)
    (by rw [← lng];exact msg.wire)
  obtain ⟨call,logged,matchOK,response,_⟩ := step
  let z := u.atCall p (mapMsg (rounded P p.x.snap).bits p.x.snap y)
  have valO : vector p.x.d z.mem.reply = (rounded P p.x.snap).O (point s w k q) := by
    rw [← id];exact response
  obtain ⟨f,measureRun,kept,past,cal,saved⟩ :=
    localWork.evaluate ms u q y z pre len id rfl valO
  have legal := measureRun.good maps.trueMap (call.good maps.trueMap
    (build.good maps.trueMap (show Good P.F₀ (a.set "inner" ms.length) from hist)))
  have run : Runs p innerQuery (a.set "inner" ms.length) z :=
    (build.append (.cons call .nil)).blockRun
  apply Safe.firstRun run
  apply Safe.cons
  apply Safe.pre (ys:=[outputPoint]) measureRun
  apply Safe.cons
  by_cases hit : (rounded P p.x.snap).test (point s w k q)
  · have savedQuery : (mapMsg (rounded P p.x.snap).bits p.x.snap y,z.mem.reply) ∈ f.past := past.symm ▸ logged
    have pass := finite_audit P hp he len pos savedQuery (legal _ savedQuery) matchOK
      (by rw [id];exact hit)
    apply Safe.yes ((score_exact cal).mpr hit)
    exact output cal.values cal.dim len (Nat.le_of_succ_le room)
      ((B.D.mono (by decide : 8 ≤ 32)).trans cap.word) (by rw [id];exact words) pass
  apply Safe.no (mt (score_exact cal).mp hit)
  apply Safe.skip
  apply Safe.skip
  apply Safe.cons
  obtain ⟨v',l,prep,same',rec',wire,ln,c,g,i,j⟩ := localWork.form ms q f saved hit
  have live : A.waiting ms q f.backend := by
    rw [kept]
    exact wait _ _ _ (same.symm ▸ paused) _ _ len pos
  have row : Cut (fine w B k) q (sample w B k q hit) l := ⟨ln,c,g,fineGER w B k q hit,i,j⟩
  exact Dialog.respond (R:=R) (ms:=ms) cap law maps.trueMap live legal prep same' row wire localWork.frame rec'
    (fun m b v h r => .skip (back m b v h r))

end FixedPoint.Online.Proof.Games
