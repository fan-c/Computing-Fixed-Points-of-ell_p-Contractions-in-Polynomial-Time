import Machine.OnlineFeatures

namespace FixedPoint.Online.Finite

def feature := at₃ "feature"
def readout := at₃ "readout"
def chi := at₂ "chi"
def unit := at₃ "unit"
def omegaAt := at₁ "omega"
def axis (u : E) := floorE (u/2)
def sign (u : E) := u-2*axis u
def flatten (j c f : E) := (j*(r "marks")+c)*(r "S")+f
def address (u j c f : E) := u*(r "linear")+flatten j c f

/-- The hypotheses are ordered by axis, then negative and positive.
The open packet gives dimension, half-tolerance and the two faces. -/
def openOuter : C := block [
  send 0 (r "nc"),send 1 (r "fee"),
  times "u" (r "hyps") (times "j" (r "d") (times "c" (r "marks") (block [
    set "lower" (-2),set "higher" 2,
    onlyIf (eq (axis (r "u")) (r "j")) (.cond (sign (r "u"))
      (onlyIf (lt (upper (r "j") (r "c")) (med (r "j"))) (set "lower" (cap (r "j") (r "c"))))
      (onlyIf (lt (med (r "j")) (mark (r "j") (r "c"))) (set "higher" (-cap (r "j") (r "c"))))),
    put₃ "low" (r "u") (r "j") (r "c") (r "lower"),put₃ "high" (r "u") (r "j") (r "c") (r "higher"),
    times "f" (r "S") (block [
      set "offset" (address (r "u") (r "j") (r "c") (r "f")),
      send (2+(r "offset")) (r "lower"),send (2+(r "nc")+(r "offset")) (r "higher")])]))),
  .call .coarseOpen (2+2*(r "nc"))]

def table : C := times "j" (r "d") (times "e" ((r "N")+1) (block [
  set "norm" 0,
  times "u" (r "hyps") (block [
    set "dot" 0,
    times "f" (r "S") (inc "dot" (feature (r "j") (r "e") (r "f")*ans (1+address (r "u") (r "j") (tag (r "j") (r "e")) (r "f")))),
    put₃ "readout" (r "u") (r "j") (r "e") (r "dot"),set "norm" (hi (r "norm") (mag (r "dot")))]),
  put₂ "chi" (r "j") (r "e") 1,put₂ "rowNorm" (r "j") (r "e") (r "norm"),
  times "u" (r "hyps") (put₃ "unit" (r "u") (r "j") (r "e") (readout (r "u") (r "j") (r "e")/(r "norm")))]))

/-- W is 2T times the vector in the note. The rescaled test is 2/3.
A zero row has unit vector zero under total rational division. -/
def weights : C := block [
  set "normW" 0,
  times "u" (r "hyps") (block [
    set "W" (3*(r "T")),
    times "j" (r "d") (times "e" ((r "N")-1) (inc "W" (chi (r "j") ((r "e")+1)*unit (r "u") (r "j") ((r "e")+1)))),
    put "omega" (r "u") (r "W"),inc "normW" (r "W")])]

def bang : C := block [
  set "again" 1,
  .loop "spin" (r "flips") (r "again") (block [
    weights,set "again" 0,
    times "j" (r "d") (times "i" ((r "N")-1) (block [
      set "e" ((r "i")+1),
      onlyIf (both (eq (r "again") 0) (lt 0 (at₂ "rowNorm" (r "j") (r "e")))) (block [
        set "projection" 0,
        times "u" (r "hyps") (inc "projection" (omegaAt (r "u")*unit (r "u") (r "j") (r "e"))),
        onlyIf (le (mag (r "projection")) (2/3))
          (block [put₂ "chi" (r "j") (r "e") (-chi (r "j") (r "e")),set "again" 1])])]))]),
  .guard (eq (r "again") 0)]

def choose : C := times "j" (r "d") (block [
  set "found" 0,
  .loop "i" (r "N") (eq (r "found") 0) (block [
    set "e" ((r "i")+1),set "pool" 0,
    times "u" (r "hyps") (inc "pool" (omegaAt (r "u")/(r "normW")*readout (r "u") (r "j") (r "e"))),
    onlyIf (either (eq (r "e") (r "N")) (le (r "pool") 0)) (block [
      put "chosen" (r "j") (r "i"),put₂ "key" (r "outer") (r "j") (r "i"),set "found" 1])]),
  .guard (r "found")])

def coef := at₃ "coef"
def key := at₂ "key"
def slope := at₂ "slope"
def offset := at₁ "intercept"
def label := at₁ "label"

/-- Each inner call leaves two signed boundary coefficients. The two
endpoint contributions may occupy the same feature block. -/
def gradient := block [
  set "err" 0,
  times "a" (r "linear") (put₂ "slope" (r "outer") (r "a") 0),
  times "j" (r "d") (times "side" 2 (block [
    set "e" (key (r "outer") (r "j")+(r "side")),set "c" (tag (r "j") (r "e")),
    set "co" (coef (r "outer") (r "j") (r "side")),
    inc "err" (mag (r "co")*mean (r "j") (r "c")),
    times "f" (r "S") (block [
      set "loc" (flatten (r "j") (r "c") (r "f")),
      put₂ "slope" (r "outer") (r "loc") (slope (r "outer") (r "loc")+(r "co")*feature (r "j") (r "e") (r "f"))])])),
  put "intercept" (r "outer") (8*(r "err"))]

def select : C := times "u" (r "hyps") (block [
  set "cost" 0,
  times "j" (r "d") (times "side" 2 (inc "cost"
    (coef (r "outer") (r "j") (r "side")*readout (r "u") (r "j") (key (r "outer") (r "j")+(r "side"))))),
  onlyIf (either (eq (r "u") 0) (lt (r "cost") (r "bestCost")))
    (block [set "bestCost" (r "cost"),put "label" (r "outer") (r "u")])])

def outerRow : C := block [
  gradient,select,send 0 (offset (r "outer")),
  times "u" (r "hyps") (times "a" (r "linear") (send (1+(r "u")*(r "linear")+(r "a"))
    (eq (r "u") (label (r "outer"))*slope (r "outer") (r "a")))),
  inc "numOuter" 1,.call .coarseRow ((r "nc")+1)]

def game : C := block [
  openOuter,set "numOuter" 0,
  .loop "outer" (r "limit") (eq (ans 0) 0)
    (block [table,bang,choose,innerGame,outerRow]),
  .guard (eq (ans 0) 1)]

end FixedPoint.Online.Finite
