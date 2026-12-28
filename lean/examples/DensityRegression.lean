import FixedPoint
import Machine
import Legacy
namespace DensityRegression
open FixedPoint.Online

-- The fine midpoint repeats the median. Each pair of adjacent spans
-- shares a knot. A row of weight zero covers the wrong half on axis 1.
def fill : C := block [
  startAxes,set "N" 2,set "winner" 0,set "nu" 1,set "numOuter" 2,
  put "posterior" 0 1,put "posterior" 1 0,
  times "j" 2 (block [
    put "med" (r "j") (1/2),
    times "e" 3 (block [
      put₂ "fine" (r "j") (r "e") (r "e"/2),
      put₂ "tag" (r "j") (r "e") (r "e"),
      put₂ "mark" (r "j") (r "e") (r "e"/3),
      put₂ "upper" (r "j") (r "e") ((r "e"+1)/3),
      put₂ "penalty" (r "j") (r "e") ((1-r "j")/5)]),
    put₂ "key" 0 (r "j") (r "j"),
    put₂ "key" 1 (r "j") (1-r "j"),
    put₃ "coef" 0 (r "j") 0 (-1/3),
    put₃ "coef" 0 (r "j") 1 (2/3),
    put₃ "coef" 1 (r "j") 0 1,
    put₃ "coef" 1 (r "j") 1 0])]

def inspect : C := block [
  times "j" 2 (block [set "base" (11*r "j"),
    send (r "base") (m (r "j")),
    times "e" 5 (send (r "base"+1+r "e") (edge (r "j") (r "e"))),
    times "bin" 4 (send (r "base"+6+r "bin") (ht (r "j") (r "bin"))),
    send (r "base"+10) (total (r "j"))]),
  .finish 22]

def sweep (n : ℕ) : Option (List ℚ) :=
  let program := block [fill,times "repeat" (.lit n) Finite.update,inspect]
  match (seek 64 128 (boot 64 program 2 2 1 false)).1 with
  | .result y => some y
  | _ => none

-- On axis 0 exactly one of incidence or the opposite side contributes.
-- Rounding the residuals 1/15, 2/15 and 0 upward at rate 128 gives
-- 9/128, 18/128 and 0. The multipliers are 393, 402 and 384 over 256.
-- On axis 1 only positive-row incidence in the right half contributes.
-- Reuse the same test inputs to stress duplicate insertion independently
-- of the earlier partition and game code.
def expected (n : ℕ) : List ℚ :=
  let u : ℚ := (393/256)^n
  let v : ℚ := (402/256)^n
  let w : ℚ := (3/2)^n
  [4,0,1/3,1/2,2/3,1,u,v,v,w,(u+v+w)/3,
   4,0,1/3,1/2,2/3,1,1,1,w,w,(1+w)/2]

#guard sweep 1 == some (expected 1)
#guard sweep 2 == some (expected 2)
#eval sweep 1
#eval sweep 2

end DensityRegression
