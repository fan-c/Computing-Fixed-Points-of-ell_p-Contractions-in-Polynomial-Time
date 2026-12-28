import Machine.OnlineScale

namespace FixedPoint.Online.Finite

/-- The geometry table is in left-to-right order. Its entries are
relative to the enclosing cell. No interpolation grid is materialized. -/
def preparePieces : C := block [
  set "half" ((r "bands")+1),put "rad" 0 0,
  powInto "stretch" (r "q") (r "bands"),
  times "b" (r "half") (block [
    put "rad" ((r "b")+1) (1/(2*(r "stretch"))),set "stretch" ((r "stretch")/(r "q"))]),
  times "b" (r "half") (block [
    set "mirror" (2*(r "half")-1-(r "b")),
    put "startOf" (r "b") (at₁ "rad" (r "b")),put "endOf" (r "b") (at₁ "rad" ((r "b")+1)),
    put "startOf" (r "mirror") (1-at₁ "rad" ((r "b")+1)),
    put "endOf" (r "mirror") (1-at₁ "rad" (r "b"))])]

def cell (a b : E) := block [
  set "ca" a,set "cb" b,set "width" ((r "cb")-(r "ca")),
  set "cells" (ceilE ((r "width")/(r "mesh"))),.guard (lt 0 (r "cells"))]

def node (i : E) := (r "ca")+(r "width")*lo i (r "cells")/(r "cells")

def vertex (i : E) : C := block [
  set "rel" (lo i (r "cells")/(r "cells")),set "band" 0,
  .loop "lookup" (2*(r "half")) (lt (at₁ "endOf" (r "band")) (r "rel")) (inc "band" 1),
  set "theta" (((r "rel")-at₁ "startOf" (r "band")) /
    (at₁ "endOf" (r "band")-at₁ "startOf" (r "band"))),
  set "base" ((r "band")*((r "degree")+1)),set "term" 1,
  times "t" (r "S") (put "vertex" (r "t") 0),
  times "t" (r "degree") (block [
    put "vertex" ((r "base")+(r "t")) ((r "term")*(1-(r "theta"))),set "term" ((r "term")*(r "theta"))]),
  put "vertex" ((r "base")+(r "degree")) (r "term")]

def phi := at₁ "phi"
def interpolate (i t : E) := block [
  set "site" i,set "mix" t,vertex (r "site"),
  times "t" (r "S") (put "phi" (r "t") ((1-(r "mix"))*at₁ "vertex" (r "t"))),
  vertex ((r "site")+1),
  times "t" (r "S") (put "phi" (r "t") (phi (r "t")+(r "mix")*at₁ "vertex" (r "t")))]

def coarseFeatures := times "j" (r "d") (times "e" ((r "N")+1) (block [
  cell (pointL (r "j") (r "e")) (pointR (r "j") (r "e")),
  set "index" ((fine (r "j") (r "e")-(r "ca"))*(r "cells")/(r "width")),
  set "first" (lo ((r "cells")-1) (floorE (r "index"))),
  interpolate (r "first") ((r "index")-(r "first")),
  times "t" (r "S") (put₃ "feature" (r "j") (r "e") (r "t") (phi (r "t")))]))

def valueAt (i : E) := block [
  vertex i,set "dot" 0,
  times "f" (r "S") (inc "dot" (at₁ "vertex" (r "f") * ans (1+(r "j")*(r "S")+(r "f"))))]

/-- Bisection of the padded grid, matching Draft.Shape.respondI.
The step count is the number of index bits. -/
def bracket := block [
  set "first" 0,set "last" (r "sites"),set "jump" (r "sites"),
  times "bit" (r "depth") (block [
    set "jump" ((r "jump")/2),set "mid" ((r "first")+(r "jump")),
    onlyIf (lt (r "mid") (r "last")) (block [valueAt (r "mid"),
      .cond (le (r "dot") 0) (set "last" (r "mid")) (set "first" (r "mid"))])]),
  valueAt (r "first"),set "leftValue" (r "dot"),valueAt ((r "first")+1),
  interpolate (r "first") ((r "leftValue")/((r "leftValue")-(r "dot")))]

def findPoint := block [
  valueAt 0,
  .cond (le (r "dot") 0) (interpolate 0 0)
    (block [valueAt (r "sites"),
      .cond (le 0 (r "dot")) (interpolate ((r "sites")-1) 1) bracket]),
  put "point" (r "j") ((1-(r "mix"))*node (r "site")+(r "mix")*node ((r "site")+1)),
  times "f" (r "S") (put₂ "lambda" (r "j") (r "f") (phi (r "f")))]

def intervalL (j : E) := fine j (at₁ "chosen" j)
def intervalR (j : E) := fine j (at₁ "chosen" j+1)

def innerQuery := block [
  send 0 (r "B"),
  times "j" (r "d") (block [
    cell (intervalL (r "j")) (intervalR (r "j")),findPoint,
    sendPoint ((r "j")+1) (at₁ "point" (r "j"))]),
  .call .map ((r "d")+1)]

def accept := block [
  set "score" 0,
  times "j" (r "d") (block [
    put "G" (r "j") ((1-(r "gamma"))*ans (r "j")-at₁ "point" (r "j")),
    set "abs" (mag (at₁ "G" (r "j"))),power (r "abs"),inc "score" ((r "abs")*(r "pw"))]),
  power ((r "eps")/2),set "threshold" ((r "eps")/2*(r "pw")),
  onlyIf (lt 0 (r "frac")) (set "threshold" (3*(r "threshold")/4)),
  onlyIf (le (r "score") (r "threshold"))
    (block [times "j" (r "d") (send (r "j") (at₁ "point" (r "j"))),.finish (r "d")])]

def innerRow := block [
  send 0 0,
  times "j" (r "d") (block [
    set "perp" 0,set "g" (at₁ "G" (r "j")),
    onlyIf (eq (at₁ "point" (r "j")) (intervalL (r "j"))) (set "perp" (lo 0 (r "g"))),
    onlyIf (eq (at₁ "point" (r "j")) (intervalR (r "j"))) (set "perp" (hi 0 (r "g"))),
    put₂ "face" (r "inner") (r "j") (r "perp"),
    times "f" (r "S") (send (1+(r "j")*(r "S")+(r "f")) (((r "g")-(r "perp"))*at₂ "lambda" (r "j") (r "f")))]),
  inc "numInner" 1,.call .fineRow ((r "nf")+1)]

def innerGame := block [
  send 0 (r "nf"),send 1 (r "fee"),
  times "v" (r "nf") (block [send (2+(r "v")) (-2),send (2+(r "nf")+(r "v")) 2]),
  .call .fineOpen (2+2*(r "nf")),
  set "numInner" 0,
  .loop "inner" (r "limit") (eq (ans 0) 0) (block [innerQuery,accept,innerRow]),
  .guard (eq (ans 0) 1),
  times "j" (r "d") (block [
    set "minus" 0,set "plus" 0,
    times "a" (r "numInner") (block [
      inc "minus" (ans (1+(r "a"))*lo 0 (at₂ "face" (r "a") (r "j"))),
      inc "plus" (ans (1+(r "a"))*hi 0 (at₂ "face" (r "a") (r "j")))]),
    put₃ "coef" (r "outer") (r "j") 0 (r "minus"),put₃ "coef" (r "outer") (r "j") 1 (r "plus")])]

end FixedPoint.Online.Finite
