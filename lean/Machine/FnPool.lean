import Machine.FnSpinSearch

noncomputable section
namespace FixedPoint.Online.Proof.Rational
open Bits Cells Selection RatGame
variable {S : Type} {p : Env S} {a v u : Point S} {m n i j k w : ℕ}
  {b : Tariff.Size} {D : Band b} {x y r₀ : ℝ}

open Design
variable [NeZero p.x.d] {P : Problem (Fin p.x.d)} {level : ℕ}
  {z : Bank (Design.scale (rounded P p.x.snap)) (n+1)}

open Games Dialog
variable {ms : List (boxGame p P level z).M}
  {q : View.Key (scale (rounded P p.x.snap)) → ℝ}
  {χ : Interior (scale (rounded P p.x.snap)) → Bool}

open Flip
variable {d : Fin p.x.d} {t : Fin ((scale (rounded P p.x.snap)).N-1)}

def poolArg := Finite.omegaAt (r "u")/r "normW"*Finite.readout (r "u") (r "j") (r "e")
def poolCmd := [set "e" (r "i"+1),set "pool" 0,times "u" (r "hyps") (inc "pool" poolArg)]
def poolNames := ["e","pool","u"]
def reach := either (eq (r "e") (r "N")) (le (r "pool") 0)
def saveChoice := block [put "chosen" (r "j") (r "i"),
  put₂ "key" (r "outer") (r "j") (r "i"),set "found" 1]
def testChoice := block (poolCmd ++ [onlyIf reach saveChoice])
def seeking := eq (r "found") 0
def choiceCmd := block [set "found" 0,.loop "i" (r "N") seeking testChoice,.guard (r "found")]

theorem testOr (a : Point S) (e f : E) :
    val a.mem (either e f) = 1 ↔ val a.mem e = 1 ∨ val a.mem f = 1 := by
  change (if val a.mem e = 1 ∨ val a.mem f=1 then (1:ℚ) else 0)=1 ↔ _
  split <;> simp_all

variable {k₀ : Fin (scale (rounded P p.x.snap)).N}

set_option maxHeartbeats 1800000 in
theorem pooling (h : Budget p (rounded P p.x.snap) (boardWidth p P level))
    (g : Mixture p P level z ms q χ a) (axis : num a "j" = d.val)
    (i : num a "i" = k₀.val) :
    let X := rounded P p.x.snap
    ∃ v, Front p poolCmd a v ∧ Same a v poolNames ∧
      (val v.mem reach = 1 ↔ k₀.val+1 = (scale X).N ∨ pooled z.view (scale X) q χ d k₀.succ ≤ 0) := by
  intro X
  let b := (a.set "e" (k₀.val+1:ℕ)).set "pool" 0
  have f : Same a b poolNames := ((Same.refl _).set (by decide) _).set (by decide) _
  have cnt : ⌊val b.mem (r "hyps")⌋₊ = allHyps p.x.d := by
    rw [reg,f.num _ (by decide),g.play.const.hyps,Nat.floor_natCast];rfl
  let L (l : Hyp (Fin p.x.d)) := mixture z.view (scale X) q χ l * line X z.view q d k₀.succ l
  have arg (l : Hyp (Fin p.x.d)) (v : Point S) (c : Same b v ["u","pool"])
      (u : num v "u" = (hypOrder _ l).val) : (val v.mem poolArg:ℝ) = L l := by
    have s := f.trans (c.more (by decide))
    have m := g.copy s (by decide)
    change ((cell v "1/omega" ⌊num v "u"⌋₊ 0 / num v "normW" *
      cube v "3/readout" ⌊num v "u"⌋₊ ⌊num v "j"⌋₊ ⌊num v "e"⌋₊:ℚ):ℝ) = _
    rw [u,hypVal,s.num "j" (by decide),c.num "e" (by decide),axis,
      show num b "e" = ↑(k₀.val+1:ℕ) from rfl,Nat.floor_natCast,Nat.floor_natCast,Nat.floor_natCast,
      Rat.cast_mul,Rat.cast_div,m.weights.sum]
    exact congrArg₂ (·*·) (congrArg (·/_) (m.weights.copied l)) ((m.play.table.values d k₀.succ).raw l)

  let B := boardWidth p P level
  have fit := (Tariff.Finite.fits X).hyp
  have widths (l : Hyp (Fin p.x.d)) : Short (64*B.W 7) (L l) := by
    have s := g.play.table.size
    have a := (s.W χ l).up (B.mono (by decide : 6 ≤ 7))
    have b := (s.total d k₀.succ l).up (B.mono (by decide : 4 ≤ 7))
    exact ((a.div (s.pool χ)).mul b).up (by unfold B;omega)
  obtain ⟨v,rn,s,eq⟩ := series (p:=p) (s:="u") (t:="pool") (e:=poolArg)
    (l:=7) B (hypOrder _) (by decide) cnt (fit.trans h.fuel) fit
    (h.cap (by decide)) (show (num b "pool":ℝ) = 0 from Rat.cast_zero)
    (Bits.zero.up (by omega)) widths arg
  rw [zero_add] at eq
  have val' : val a.mem (r "i"+1) = ↑(k₀.val+1:ℕ) := by
    change num a "i"+1 = _;rw [i,Nat.cast_succ]
  have cap : k₀.val+1 ≤ p.W := (show k₀.val+1 ≤ (scale X).N from k₀.isLt).trans
    (Nat.le_trans (Nat.le_succ _) ((Tariff.Finite.fits X).edges.trans h.digit))
  have fr := f.trans (s.more (by decide))
  refine ⟨v,.cons (.set val' (fit_nat (p:=p) cap)) (.cons (.set rfl (fit_zero _)) (.cons rn .nil)),
    fr,?_⟩
  rw [reach,testOr,testEq,testLe,reg,reg,reg,s.num "e" (by decide),
    show num b "e" = ↑(k₀.val+1:ℕ) from rfl,fr.num "N" (by decide),g.play.const.countN,
    eq,Nat.cast_inj,show val v.mem 0 = 0 from rfl,Rat.cast_zero];rfl

end FixedPoint.Online.Proof.Rational
