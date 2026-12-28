import Machine.OnlineFlow

namespace FixedPoint.Online

def powInto (dst : String) (x n : E) : C := block [
  set "powerBase" x, set "powerExp" n, set dst 1,
  times "powerStep" (r "powerExp") (set dst (r dst * (r "powerBase")))]

def logInto (dst : String) (base goal : E) : C := block [
  set "logBase" base, set "logGoal" goal, set "curPow" 1, set dst 0,
  .loop "logStep" (r "limit") (lt (r "curPow") (r "logGoal")) (block [
    set "curPow" ((r "curPow")*(r "logBase")), inc dst 1]),
  .guard (le (r "logGoal") (r "curPow"))]

def dl (dst : String) (goal : E) := logInto dst 2 goal

def startAxes := times "axis" (r "d") (block [
  put "m" (r "axis") 1, put₂ "edge" (r "axis") 0 0, put₂ "edge" (r "axis") 1 1, put₂ "u" (r "axis") 0 1,
  put "Z" (r "axis") 1])

def edge := at₂ "edge"
def ht := at₂ "u"
def m := at₁ "m"
def total := at₁ "Z"

/-- Split a piece at a new interior knot, copying its old height.
Endpoints have zero mass. The shift goes from right to left. -/
def insertKnot (axis value : E) : C := block [
  set "ja" axis,set "cut" value,
  set "pos" 0,
  .loop "scan" (m (r "ja")) (lt (edge (r "ja") (r "pos")) (r "cut")) (inc "pos" 1),
  onlyIf (lt (r "cut") (edge (r "ja") (r "pos"))) (block [
    set "top" (m (r "ja")),
    times "move" ((r "top")+1-(r "pos")) (block [
      set "from" ((r "top")-(r "move")),
      put₂ "edge" (r "ja") ((r "from")+1) (edge (r "ja") (r "from")),
      put₂ "u" (r "ja") (r "from") (ht (r "ja") ((r "from")-1))]),
    put₂ "edge" (r "ja") (r "pos") (r "cut"),put "m" (r "ja") ((r "top")+1)])]

def areaTo (axis x : E) := block [
  set "area" 0,set "ja" axis,set "endpt" x,
  times "piece" (m (r "ja")) (inc "area" (ht (r "ja") (r "piece") *
    hi 0 (lo (r "endpt") (edge (r "ja") ((r "piece")+1))-edge (r "ja") (r "piece"))))]

def recount (axis : E) := block [areaTo axis 1,put "Z" axis (r "area")]

/-- Invert the unnormalized integral with an optional constant density.
Set extra to zero for quantiles and to ceil(2Z)/2 for signed ranks. -/
def invert (axis prob extra : E) := block [
  set "ja" axis,set "bias" extra,set "need" (prob*(total (r "ja")+(r "bias"))),
  set "inv" 0,set "found" 0,
  .loop "piece" (m (r "ja")) (eq (r "found") 0) (block [
    set "height" (ht (r "ja") (r "piece")+(r "bias")),
    set "start" (edge (r "ja") (r "piece")),
    set "weight" ((r "height")*(edge (r "ja") ((r "piece")+1)-(r "start"))),
    .cond (le (r "need") (r "weight"))
      (block [set "inv" ((r "start")+(r "need")/(r "height")),set "found" 1])
      (set "need" ((r "need")-(r "weight")))]),
  .guard (r "found")]

def snapAt (x : E) := hi 0 (ceilE (x*(r "grid")-1/2))/(r "grid")
def sendPoint (i x : E) :=
  C.cond (r "snap") (send i (snapAt x)) (send i x)

end FixedPoint.Online
