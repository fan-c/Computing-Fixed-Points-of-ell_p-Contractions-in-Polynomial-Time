import Machine.OnlineGames

namespace FixedPoint.Online.Finite

def posterior := at₁ "posterior"
def selected (i : E) := ans (1+i)*eq (label i) (r "u")

/-- Compare the conditional optima by maximizing each non-normalized
linear form coordinate by coordinate. Include only positive label masses. -/
def condition : C := block [
  set "haveWinner" 0,
  times "u" (r "hyps") (block [
    set "prob" 0,set "worst" 0,
    times "a" (r "numOuter") (block [
      inc "prob" (selected (r "a")),inc "worst" (selected (r "a")*offset (r "a"))]),
    onlyIf (lt 0 (r "prob")) (block [
      times "j" (r "d") (times "c" (r "marks") (times "f" (r "S") (block [
        set "aggregate" 0,
        times "a" (r "numOuter") (inc "aggregate" (selected (r "a")*slope (r "a") (flatten (r "j") (r "c") (r "f")))),
        inc "worst" (hi ((r "aggregate")*at₃ "low" (r "u") (r "j") (r "c")) ((r "aggregate")*at₃ "high" (r "u") (r "j") (r "c")))]))),
      onlyIf (either (eq (r "haveWinner") 0) (lt ((r "worst")/(r "prob")) (r "best"))) (block [
        set "winner" (r "u"),set "den" (r "prob"),set "best" ((r "worst")/(r "prob")),set "haveWinner" 1])])]),
  .guard (r "haveWinner"),set "nu" ((r "mu")/2),
  times "a" (r "numOuter") (block [
    put "posterior" (r "a") (ans (1+(r "a"))*eq (label (r "a")) (r "winner")/(r "den")),
    inc "nu" (posterior (r "a")*offset (r "a"))]),
  .guard (lt 0 (r "nu"))]

def covers (x l h : E) := both (le l x) (le x h)

def reward : C := block [
  set "sample" ((edge (r "j") (r "bin")+edge (r "j") ((r "bin")+1))/2),
  set "incidence" 0,set "resid" 0,
  set "other" (eq (r "j") (axis (r "winner"))*(1-eq (lt (med (r "j")) (r "sample")) (sign (r "winner")))),
  times "a" (r "numOuter") (onlyIf (lt 0 (posterior (r "a"))) (block [
    set "k" (key (r "a") (r "j")),
    onlyIf (covers (r "sample") (fine (r "j") (r "k")) (fine (r "j") ((r "k")+1))) (set "incidence" 1),
    times "side" 2 (block [
      set "c" (tag (r "j") ((r "k")+(r "side"))),
      onlyIf (covers (r "sample") (mark (r "j") (r "c")) (upper (r "j") (r "c")))
        (inc "resid" (posterior (r "a")*mag (coef (r "a") (r "j") (r "side"))*penalty (r "j") (r "c")))])])),
  set "prize" (ceilE (64*(r "d")*((r "incidence")+(r "other")+(r "resid")/(r "nu")))/(64*(r "d"))),
  put₂ "u" (r "j") (r "bin") (ht (r "j") (r "bin")*(1+(r "prize")/2))]

def update := times "j" (r "d") (block [
  insertKnot (r "j") (med (r "j")),
  times "e" ((r "N")+1) (block [
    insertKnot (r "j") (fine (r "j") (r "e")),insertKnot (r "j") (pointL (r "j") (r "e")),insertKnot (r "j") (pointR (r "j") (r "e"))]),
  times "bin" (m (r "j")) reward,recount (r "j")])

def roundBody := block [partitions,coarseFeatures,game,condition,update]
def program := block [constants,preparePieces,times "epoch" (r "rounds") roundBody,.guard 0]

end FixedPoint.Online.Finite
