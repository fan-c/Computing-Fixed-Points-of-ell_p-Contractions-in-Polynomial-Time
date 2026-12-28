import Machine.OnlineDensity

/-! Signed program. Clouds store the integer lattice coordinates z/h.
The wire for a map call contains B followed by the point. A basic LP
contains the two dimensions, the candidate-major balance matrix and the
tangent price vector. The return is the full primal mass vector. -/
namespace FixedPoint.Online.Signed

def setup : C := block [
  set "gamma" ((r "eps")/(4*(r "d"))),set "delta" ((r "gamma")*(r "eps")/16),
  dl "Lambda" (2*(r "d")/(r "delta")),
  set "h" (1/(16384*(r "d")*(r "d")*(r "Lambda")*(r "Lambda"))),
  set "steps" (2*(r "d")*(r "Lambda")/(r "h")),
  set "factor" (1-(r "h")/(2*(r "d"))),set "q" (1+1/(64*(r "d")*(r "Lambda"))),
  set "cutoff" ((r "delta")/(4*((r "d")+1)*((r "d")+(r "steps")*(r "h")))),
  dl "radiusBits" ((r "d")/(r "delta")),set "rounds" (3*(r "d")*(r "radiusBits")+1),
  powInto "decay" (r "factor") (r "steps"),
  dl "B" (hi (16*(r "d")/((r "h")*(r "decay"))) (16*(r "d")/(r "delta"))),
  set "grid" (r "curPow"),
  startAxes]

def old := at₂ "old"
def candidate := at₂ "candidate"
def mass := at₁ "mass"
def x := at₂ "x"

def initCloud : C := block [
  set "size" 1,put "mass" 0 1,set "remain" 1,
  times "j" (r "d") (put₂ "old" 0 (r "j") 0)]

def signedPower (e : E) := block [
  set "exponent" e,powInto "moment" (r "q") (mag (r "exponent")),
  onlyIf (lt (r "exponent") 0) (set "moment" (1/(r "moment")))]

def denom : C := times "coord" (r "d") (times "sign" 2 (block [
  set "sum" 0,
  times "atom" (r "size") (block [
    signedPower ((2*(r "sign")-1)*old (r "atom") (r "coord")),
    inc "sum" (mass (r "atom")*(r "moment"))]),
  put₂ "den" (r "coord") (r "sign") (r "sum")]))

def tangent : C := block [
  set "price" 0,
  times "coord" (r "d") (times "sign" 2 (block [
    signedPower ((2*(r "sign")-1)*candidate (r "col") (r "coord")),
    inc "price" ((r "moment")/at₂ "den" (r "coord") (r "sign"))])),
  put "cost" (r "col") (r "price")]

def physical (row : E) (name : String) := block [
  send 0 (r "B"),
  times "j" (r "d") (block [
    set "logical" (clip ((r "h")*at₂ name row (r "j"))),
    invert (r "j") (r "logical") (ceilE (2*total (r "j"))/2),
    put₂ "x" row (r "j") (r "inv"),sendPoint ((r "j")+1) (r "inv")]),
  .call .map ((r "d")+1)]

def residual := times "j" (r "d") (block [
  set "z" ((r "h")*candidate (r "col") (r "j")),
  set "G" (clip (r "z")+((1-(r "gamma"))*ans (r "j")-x (r "col") (r "j"))/2),
  put₂ "balance" (r "col") (r "j") ((1-(r "remain"))*(r "G")-(r "z"))])

def expand : C := block [
  set "remain" ((r "remain")*(r "factor")),set "col" 0,
  times "moveCoord" (r "d") (times "direction" 2 (times "source" (r "size") (block [
    times "j" (r "d") (put₂ "candidate" (r "col") (r "j")
      (old (r "source") (r "j")+eq (r "moveCoord") (r "j")*(2*(r "direction")-1))),
    tangent,physical (r "col") "candidate",residual,inc "col" 1])))]

def optimize : C := block [
  send 0 (r "col"),send 1 (r "d"),
  times "a" (r "col") (block [
    times "j" (r "d") (send (2+(r "a")*(r "d")+(r "j")) (at₂ "balance" (r "a") (r "j"))),
    send (2+(r "col")*(r "d")+(r "a")) (at₁ "cost" (r "a"))]),
  .call .basic (2+(r "col")*((r "d")+1)),
  set "size" 0,
  times "a" (r "col") (onlyIf (lt 0 (ans (r "a"))) (block [
    put "mass" (r "size") (ans (r "a")),
    times "j" (r "d") (put₂ "old" (r "size") (r "j") (candidate (r "a") (r "j"))),
    inc "size" 1])),
  .guard (both (lt 0 (r "size")) (le (r "size") ((r "d")+1)))]

def homotopy := times "stage" (r "steps") (block [denom,expand,optimize])

/-- The final support filter is independent of the conditioned masses.
The first passing point is retained while all support queries are billed. -/
def screen : C := block [
  set "hit" 0,set "kept" 0,
  times "j" (r "d") (block [put "lo" (r "j") 1,put "hi" (r "j") 0]),
  times "a" (r "size") (onlyIf (le (r "cutoff") (mass (r "a"))) (block [
    inc "kept" 1,physical (r "a") "old",set "norm" 0,
    times "j" (r "d") (block [
      inc "norm" (mag ((1-(r "gamma"))*ans (r "j")-x (r "a") (r "j"))),
      put "lo" (r "j") (lo (at₁ "lo" (r "j")) (x (r "a") (r "j"))),
      put "hi" (r "j") (hi (at₁ "hi" (r "j")) (x (r "a") (r "j")))]),
    onlyIf (both (eq (r "hit") 0) (le (r "norm") ((r "eps")/2+2*(r "d")/(r "grid"))))
      (block [set "hit" 1,set "winner" (r "a")]) ])),
  .guard (lt 0 (r "kept")),
  onlyIf (r "hit") (block [times "j" (r "d") (send (r "j") (x (r "winner") (r "j"))),.finish (r "d")])]

def doubleIntervals := times "j" (r "d") (block [
  set "left" (at₁ "lo" (r "j")),set "right" (at₁ "hi" (r "j")),
  insertKnot (r "j") (r "left"),insertKnot (r "j") (r "right"),
  times "b" (m (r "j")) (onlyIf
    (both (le (r "left") (edge (r "j") (r "b"))) (le (edge (r "j") ((r "b")+1)) (r "right")))
    (put₂ "u" (r "j") (r "b") (2*ht (r "j") (r "b")))),
  recount (r "j")])

def program := block [setup,times "epoch" (r "rounds") (block [
  initCloud,homotopy,screen,doubleIntervals]),.guard 0]

end FixedPoint.Online.Signed
