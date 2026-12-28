import Machine.OnlineDensity

namespace FixedPoint.Online.Finite

/-- The binomial recurrence includes the degree M+6 term. -/
def series (u : E) : C := block [
  set "arg" u,set "series" 1,set "term" 1,
  times "deg" ((r "M")+6) (block [
    set "term" ((r "term")*((r "deg")-(r "frac"))*(r "arg")/((r "deg")+1)),inc "series" (r "term")])]

/-- The register pw receives RatGame.pw. The bottom scale uses the
linear continuation, including the boundary where the pieces agree. -/
def power (u : E) : C := block [
  set "unit" u,powInto "pw" (r "unit") (r "integer"),
  onlyIf (lt 0 (r "frac")) (block [
    set "taken" 0,
    .loop "scale" (r "M") (lt (r "unit") (1/2)) (block [
      set "pw" ((r "pw")*(r "halfSeries")),set "unit" (2*(r "unit")),inc "taken" 1]),
    .cond (eq (r "taken") (r "M")) (set "pw" ((r "pw")*(r "unit")))
      (block [series (1-(r "unit")),set "pw" ((r "pw")*(r "series"))])])]

def constants := block [
  set "gamma" ((r "eps")/(8*(r "d"))),set "delta" ((r "gamma")*(r "eps")/(1024*(r "d"))),
  powInto "marginPower" ((r "eps")/8) (ceilE (r "p")),
  set "mu" ((r "gamma")/2*(r "marginPower")),set "zeta" ((r "mu")/(8*(r "d"))),
  set "fee" ((r "zeta")/2),set "exp" ((r "p")-1),
  set "integer" (floorE (r "exp")),set "frac" ((r "exp")-(r "integer")),
  dl "B" (16*(r "d")*(r "d")/(r "mu")),set "grid" (r "curPow"),
  dl "acc" (1/(r "fee")),set "M" (ceilE ((r "acc")/(r "exp"))),
  powInto "tiny" (1/2) (r "M"),
  series (1/2),set "halfSeries" (r "series"),
  dl "meshDepth" (4*(r "p")/(r "zeta")),
  set "depth" (ceilE ((r "meshDepth")/lo 1 (r "exp"))),
  powInto "sites" 2 (r "depth"),set "mesh" (1/(r "sites")),
  set "q" (1+1/(4*(r "p"))),logInto "bands" (r "q") (r "sites"),
  dl "degree" (4/(r "zeta")),
  set "S" (2*((r "bands")+1)*((r "degree")+1)),
  set "L" (96*(r "d")*(r "d")*(r "d")*(r "S")*(1+(r "M"))),
  dl "vbits" (192*(r "d")*(r "d")*(r "L")),powInto "R" 2 (ceilE ((r "vbits")/(r "exp"))),
  set "rho" (1/(r "R")),set "N" ((r "L")*(r "R")),
  dl "radBits" (1/(r "delta")),set "rounds" (64*(r "d")*(r "radBits")+1),
  set "hyps" (2*(r "d")),set "T" ((r "d")*((r "N")-1)),
  set "flips" (9*(r "hyps")*(r "T")*(r "T")+1),
  set "layers" 0,set "offset" (r "tiny"),
  .loop "k" (r "limit") (le (r "offset") 1) (block [
    put "gap" (r "k") (r "offset"),inc "layers" 1,set "offset" ((r "offset")*(1+(r "rho")))]),
  .guard (lt 1 (r "offset")),
  set "marks" ((r "R")+1+2*(r "layers")),
  set "nf" ((r "d")*(r "S")),set "linear" ((r "nf")*(r "marks")),set "nc" ((r "hyps")*(r "linear")),
  startAxes]

def med := at₁ "med"
def fine := at₂ "fine"
def mark := at₂ "mark"
def upper := at₂ "upper"
def tag := at₂ "tag"
def cap := at₂ "cap"
def penalty := at₂ "penalty"
def mean := at₂ "mean"
def pointL (j e : E) := mark j (tag j e)
def pointR (j e : E) := upper j (tag j e)

def rawMark (i x : E) := C.cond (both (le 0 x) (lt x 1))
  (put₂ "mark" (r "j") i x) (put₂ "mark" (r "j") i 0)

def axisKnots := block [
  invert (r "j") (1/2) 0,put "med" (r "j") (r "inv"),
  times "e" ((r "N")+1) (block [invert (r "j") ((r "e")/(r "N")) 0,put₂ "fine" (r "j") (r "e") (r "inv")]),
  times "e" (r "R") (block [invert (r "j") ((r "e")/(r "R")) 0,rawMark (r "e") (r "inv")]),
  rawMark (r "R") (med (r "j")),
  times "k" (r "layers") (block [
    rawMark ((r "R")+1+2*(r "k")) (med (r "j")-at₁ "gap" (r "k")),
    rawMark ((r "R")+2+2*(r "k")) (med (r "j")+at₁ "gap" (r "k"))])]

/-- Repeated addresses share a span. Only the first copy is selected.
The cell to the left is used at a common endpoint. -/
def coarseCells := times "c" (r "marks") (block [
  set "startCell" (mark (r "j") (r "c")),set "endCell" 1,
  times "z" (r "marks") (onlyIf (lt (r "startCell") (mark (r "j") (r "z")))
    (set "endCell" (lo (r "endCell") (mark (r "j") (r "z"))))),
  put₂ "upper" (r "j") (r "c") (r "endCell"),
  power (hi ((r "startCell")-med (r "j")) (med (r "j")-(r "endCell"))),
  .cond (eq (r "frac") 0) (put₂ "cap" (r "j") (r "c") ((r "pw")/2)) (put₂ "cap" (r "j") (r "c") (9*(r "pw")/16)),
  power ((r "endCell")-(r "startCell")),
  put₂ "penalty" (r "j") (r "c") (hi 0 ((r "pw")-(r "zeta"))),
  areaTo (r "j") (r "startCell"),set "before" (r "area"),areaTo (r "j") (r "endCell"),
  put₂ "mean" (r "j") (r "c") (((r "area")-(r "before"))/total (r "j") * penalty (r "j") (r "c"))])

def labels := times "e" ((r "N")+1) (block [
  set "best" 0,
  times "c" (r "marks") (onlyIf
    (both (lt (mark (r "j") (r "c")) (fine (r "j") (r "e"))) (lt (mark (r "j") (r "best")) (mark (r "j") (r "c"))))
    (set "best" (r "c"))),
  put₂ "tag" (r "j") (r "e") (r "best")])

def partitions := times "j" (r "d") (block [axisKnots,coarseCells,labels])

end FixedPoint.Online.Finite
