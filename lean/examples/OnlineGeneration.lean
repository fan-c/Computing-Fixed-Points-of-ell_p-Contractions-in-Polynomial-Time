import FixedPoint
import Machine
import Legacy
open FixedPoint.Online
namespace CheckOnline

def demo (a : C) (p eps : ℚ) := boot 128 a 1 p eps false

def packet (s : State) : Option Request :=
  match (seek 128 256 s).1 with
  | .ask q _ => some q
  | _ => none

def talk (s : State) (next : List ℚ) : Option State :=
  match (seek 128 256 s).1 with
  | .ask _ saved => respond 128 256 saved next
  | _ => none

def run : State → List (List ℚ) → Option State
  | s,[] => some s
  | s,x::xs => (talk s x).bind fun u => run u xs

def result (s : State) : Option (List ℚ) :=
  match (seek 128 256 s).1 with
  | .result x => some x
  | _ => none

def aliasTest := block [set "u" 1,put "u" 0 2,put₂ "u" 0 0 3,put₃ "u" 0 0 0 4,
  send 0 (r "u"),send 1 (at₁ "u" 0),send 2 (ht 0 0),send 3 (at₃ "u" 0 0 0),.finish 4]
#guard result (demo aliasTest 1 1) == some [1,2,3,4]

-- Reduced parameters exercise control paths only.
def one := demo (block [
  set "h" (1/4),set "gamma" (1/4),set "B" 4,set "grid" 16,set "q" (5/4),
  set "steps" 1,set "factor" (7/8),set "cutoff" (1/10),startAxes,
  Signed.initCloud,Signed.homotopy,Signed.screen,Signed.doubleIntervals,
  send 0 (total 0),.finish 1]) 1 (1/2)

def law : List ℚ := [57/121,64/121]
#guard (packet one) == some ⟨.map,[4,0]⟩
#guard ((run one [[0]]).bind packet) == some ⟨.map,[4,1/4]⟩
#guard ((run one [[0],[1/4]]).bind packet) == some ⟨.basic,[2,1,1/4,-57/256,41/20,41/20]⟩
#guard ((run one [[0],[1/4],law,[0],[1/4]]).bind result) == some [0]
#guard ((run one [[0],[1/4],law,[1],[1]]).bind result) == some [5/4]

def two := demo (block [
  set "gamma" (1/8),set "integer" 1,set "frac" 0,set "mesh" (1/2),set "depth" 1,
  set "sites" 2,set "bands" 1,set "q" (9/8),set "degree" 1,set "S" 8,
  set "fee" (1/32),set "mu" (1/4),set "zeta" (1/16),set "B" 4,set "grid" 16,
  set "nf" 8,set "N" 2,set "R" 2,set "rho" (1/2),set "layers" 0,set "marks" 3,
  set "hyps" 2,set "nc" 48,set "linear" 24,set "T" 1,set "flips" 19,
  startAxes,Finite.preparePieces,Finite.roundBody,
  send 0 (r "winner"),send 1 (r "nu"),send 2 (total 0),send 3 (m 0),.finish 4]) 2 (1/2)
def outer : List ℚ := 0::List.replicate 48 0
def inner (q : ℚ) := 0::List.replicate 8 q
#guard ((packet two).map fun r => (r.port,r.data.length)) == some (.coarseOpen,98)
#guard ((run two [outer]).bind packet) == some ⟨.fineOpen,[8,1/32] ++ List.replicate 8 (-2) ++ List.replicate 8 2⟩
#guard ((run two [outer,inner 0]).bind packet) == some ⟨.map,[4,0]⟩
#guard ((run two [outer,inner 0,[0]]).bind result) == some [0]
#guard ((run two [outer,inner 1]).bind packet) == some ⟨.map,[4,1/2]⟩
#guard ((run two [outer,inner 1,[1]]).bind packet) == some ⟨.fineRow,List.replicate 9 0⟩
#guard ((run two [outer,inner 1,[1],[1,1]]).bind packet) == some ⟨.coarseRow,[21/32] ++ List.replicate 7 0 ++ [3/8] ++ List.replicate 40 0⟩
#guard ((run two [outer,inner 1,[1],[1,1],[1,1]]).bind result) == some [0,25/32,199/128,2]

def testMap := demo (block [set "grid" 16,send 0 (snapAt (5/32)),send 1 (snapAt (6/32)),.finish 2]) 1 1
#guard result testMap == some [1/8,3/16]

def testBits := demo (block [set "integer" 0,set "frac" (1/2),set "M" 2,Finite.series (1/2),
  set "halfSeries" (r "series"),Finite.power (1/8),send 0 (r "pw"),.finish 1]) (3/2) 1
#guard result testBits == some [Check.pw (1/2) 2 (1/8)]

def cert (p : ℚ) : Input := ⟨1,p,1,false⟩
def record (k : ℕ) (a b : ℚ) : Check.Exchange := (⟨.map,[k,a]⟩,[b])
def evidence := record (Check.manyB 1 (3/2) 1)
#guard audit (cert (3/2)) [evidence 0 0] [0]
#guard !(audit (cert (3/2)) [evidence 0 1] [0])
#guard !(audit (cert (3/2)) [evidence 1 0] [0])
#guard !(audit (cert (3/2)) [record 1 0 0] [0])
#guard !(audit (cert (3/2)) [] [0])
#guard Check.oneL 1 1 == 7
#guard Check.oneK 1 1 == 11239424
#guard Check.manyB 1 2 1 == 14
#guard Check.manyM 1 2 1 == 14
#guard Check.nearest 4 (5/32) == 1/8
#guard Check.nearest 4 (11/32) == 5/16
def crossing : List ℚ := [0,1,0,0,0,0,0,0,-1]
#guard ((run two [outer,crossing]).bind packet) == some ⟨.map,[4,1/4]⟩
#guard ((run two [outer,crossing,[1/4]]).bind result) == some [1/4]
#guard ((run two [outer,inner 1,[1],inner 0]).bind packet) == some ⟨.map,[4,0]⟩
#guard ((run two [outer,inner 1,[1],[1,1],outer,inner 1,[1],[1,1],[1,0,1]]).bind result)
  == some [0,25/32,199/128,2]

def tiny : C := block [set "v" 2,send 0 (r "v"),.call .map 1,
  .cond (le (ans 0) (1/2)) (send 0 (2*ans 0)) (send 0 0),.finish 1]

def go (q : ℚ) : Option (List ℚ) := do
  let first := resume 3 4 tiny (start 3 tiny (cert 2))
  match first.event with
  | .ask req t =>
    guard (req == ⟨.map,[2]⟩)
    let u ← respond 3 4 t [q]
    match (resume 3 4 tiny u).event with
    | .result x => some x
    | _ => none
  | _ => none

#guard (go (1/4)) == some [1/2]
#guard (go (3/4)) == some [0]
#guard (go (1/64)).isNone

-- Both actual controllers stop under deliberately insufficient caps.
def rejectSmall (p : ℚ) : Bool :=
  match (FixedPoint.Online.run (cert p) 0 (fun (_ : Unit) _ => ([],())) ()).2 with
  | .stopped => true
  | _ => false
#guard rejectSmall 1
#guard rejectSmall 2


-- A second signed stage reads both previous moments, including aliases.
def oldCloud := demo (block [
  set "h" (1/4),set "gamma" (1/4),set "B" 4,set "grid" 16,set "q" (5/4),
  set "steps" 2,set "factor" (7/8),set "cutoff" (1/10),startAxes,
  Signed.initCloud,Signed.homotopy,Signed.screen]) 1 (1/2)
def receipts : List (List ℚ) := [[0],[1/4],law,[0],[0],[0],[1/2]]
def secondLP : Request :=
  let a : ℚ := 2420/2449
  let b : ℚ := 2420/2512
  ⟨.basic,[4,1,1/2,0,0,-407/1024,(25/16)*a+(16/25)*b,a+b,a+b,(16/25)*a+(25/16)*b]⟩
#guard ((run oldCloud receipts).bind packet) == some secondLP
#guard ((run oldCloud (receipts ++ [[0,1,0,0],[0]])).bind result) == some [0]

-- Trigger an eligible sign with projection -1/4 and then stabilize.
def flip := demo (block [
  set "hyps" 2,set "T" 1,set "N" 2,set "flips" 19,
  put₂ "chi" 0 1 1,put₂ "rowNorm" 0 1 1,
  put₃ "unit" 0 0 1 (-1),put₃ "unit" 1 0 1 (1/2),
  Finite.bang,send 0 (Finite.chi 0 1),
  send 1 (Finite.omegaAt 0),send 2 (Finite.omegaAt 1),.finish 3]) 2 1
#guard result flip == some [-1,4,5/2]

def conditioning := demo (block [
  set "hyps" 2,set "S" 1,set "marks" 1,set "mu" 1,set "numOuter" 3,
  times "u" 2 (block [
    put₃ "low" (r "u") 0 0 (-2),put₃ "high" (r "u") 0 0 2]),
  put "label" 0 0,put "label" 1 0,put "label" 2 1,
  put "intercept" 0 (1/4),put "intercept" 1 0,put "intercept" 2 0,
  put₂ "slope" 0 0 1,put₂ "slope" 1 0 (-1),put₂ "slope" 2 0 1,
  .call .coarseRow 0,Finite.condition,send 0 (r "winner"),send 1 (r "nu"),
  send 2 (Finite.posterior 0),send 3 (Finite.posterior 1),
  send 4 (Finite.posterior 2),.finish 5]) 2 1
#guard ((run conditioning [[1,1/4,1/4,1/2]]).bind result) == some [0,5/8,1/2,1/2,0]

def powerTest (n i : ℕ) :=
  let a := demo (block [
    set "exp" (.lit n / (3:E)),set "integer" (floorE (r "exp")),
    set "frac" (r "exp"-r "integer"),set "M" 3,
    Finite.series (1/2),set "halfSeries" (r "series"),Finite.power (.lit i / (16:E)),
    send 0 (r "pw"),.finish 1]) 2 1
  result a == some [Check.pw ((n:ℚ)/3) 3 ((i:ℚ)/16)]

-- 136 separate values, including the low branch, joins and integral powers.
#guard (List.range 8).all (fun n => (List.range 17).all (powerTest (n+1)))

end CheckOnline
