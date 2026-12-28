import Machine.FnWeightsRun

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

def projArg := Finite.omegaAt (r "u")*Finite.unit (r "u") (r "j") (r "e")
def projScratch := ["u","projection"]
def projCmd := [set "projection" 0,times "u" (r "hyps") (inc "projection" projArg)]
def trigger := both (eq (r "again") 0) (lt 0 (at₂ "rowNorm" (r "j") (r "e")))
def threshold := le (mag (r "projection")) (2/3)

theorem testAnd (a : Point S) (e f : E) :
    val a.mem (both e f) = 1 ↔ val a.mem e = 1 ∧ val a.mem f = 1 := by
  change (if val a.mem e = 1 ∧ val a.mem f=1 then (1:ℚ) else 0)=1 ↔ _
  split <;> simp_all

theorem testEq (a : Point S) (e f : E) :
    val a.mem (eq e f) = 1 ↔ val a.mem e = val a.mem f := by
  change (if val a.mem e = val a.mem f then (1:ℚ) else 0)=1 ↔ _
  split <;> simp_all

theorem testLt (a : Point S) (e f : E) :
    val a.mem (lt e f) = 1 ↔ (val a.mem e:ℝ) < val a.mem f := by
  change (if val a.mem e < val a.mem f then (1:ℚ) else 0)=1 ↔ _
  split <;> simp_all

theorem testLe (a : Point S) (e f : E) :
    val a.mem (le e f) = 1 ↔ (val a.mem e:ℝ) ≤ val a.mem f := by
  change (if val a.mem e ≤ val a.mem f then (1:ℚ) else 0)=1 ↔ _
  split <;> simp_all

theorem thresholdTest (a : Point S) :
    val a.mem threshold = 1 ↔ |(num a "projection":ℝ)| ≤ 2/3 := by
  rw [threshold,testLe,magCast]
  have z : (val a.mem (2/3):ℝ) = 2/3 := by change (((2:ℚ)/3:ℚ):ℝ) = _;norm_num
  rw [z]

theorem triggerTest (g : Active p P level z ms q χ a) (axis : num a "j" = d.val)
    (edge : num a "e" = (t.val+1:ℕ)) :
    val a.mem trigger = 1 ↔ num a "again" = 0 ∧
      0 < Flip.norm (xi z.view (scale (rounded P p.x.snap)) q (d,t)) := by
  rw [trigger,testAnd,testEq,testLt]
  change num a "again" = 0 ∧ ((0:ℚ):ℝ) < (cell a "2/rowNorm" ⌊num a "j"⌋₊ ⌊num a "e"⌋₊:ℝ) ↔ _
  rw [axis,edge,Nat.floor_natCast,Nat.floor_natCast,Rat.cast_zero]
  exact and_congr_right fun _ => iff_of_eq
    (congrArg (0 < ·) (g.table.values d (View.interior _ t).castSucc).norm)

set_option maxHeartbeats 1500000 in
theorem project (h : Budget p (rounded P p.x.snap) (boardWidth p P level))
    (g : Mixture p P level z ms q χ a) (axis : num a "j" = d.val)
    (edge : num a "e" = (t.val+1:ℕ)) :
    let X := rounded P p.x.snap
    ∃ v, Front p projCmd a v ∧ Same a v projScratch ∧
      (num v "projection":ℝ) = proj (arm X z.view q χ) (xi z.view (scale X) q (d,t)) := by
  intro X
  let b := a.set "projection" 0
  have f : Same a b projScratch := (Same.refl _).set (by decide) _
  have cnt : ⌊val b.mem (r "hyps")⌋₊ = allHyps p.x.d := by
    rw [reg,f.num _ (by decide),g.play.const.hyps,Nat.floor_natCast];rfl
  have arg (l : Hyp (Fin p.x.d)) (v : Point S) (c : Same b v projScratch)
      (u : num v "u" = (hypOrder _ l).val) :
      (val v.mem projArg:ℝ) = arm X z.view q χ l*unitVec (xi z.view (scale X) q (d,t)) l := by
    have s := f.trans c
    have m := g.copy s (by decide)
    change ((cell v "1/omega" ⌊num v "u"⌋₊ 0 *
      cube v "3/unit" ⌊num v "u"⌋₊ ⌊num v "j"⌋₊ ⌊num v "e"⌋₊:ℚ):ℝ) = _
    rw [u,hypVal,s.num "j" (by decide),s.num "e" (by decide),axis,edge,
      Nat.floor_natCast,Nat.floor_natCast,Nat.floor_natCast,Rat.cast_mul]
    exact congrArg₂ (·*·) (m.weights.copied l) ((m.play.table.values d (View.interior _ t).castSucc).unit l)
  have fit := (Tariff.Finite.fits X).hyp
  obtain ⟨v,rn,s,eq⟩ := series (p:=p) (s:="u") (t:="projection") (e:=projArg)
    (l:=6) (boardWidth p P level) (hypOrder _) (by decide) cnt (fit.trans h.fuel) fit
    (h.cap (by decide)) (show (num b "projection":ℝ) = 0 from Rat.cast_zero)
    (Bits.zero.up (by omega)) (g.play.table.size.projTerm χ (d,t)) arg
  rw [zero_add] at eq
  exact ⟨v,.cons (.set rfl (fit_zero _)) (.cons rn .nil),f.trans s,eq⟩

end FixedPoint.Online.Proof.Rational
