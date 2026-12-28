import Machine.FnProbRun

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

open Check Finset
variable {c₀ : (boxGame p P level z).Cert} {l : Hyp (Fin p.x.d)}

variable {r₀' : List ℚ} {i₀ : View.Coord (scale (rounded P p.x.snap))}

def aggArg := selMass*Finite.slope (r "a") locExpr
def aggCmd := [set "aggregate" 0,times "a" (r "numOuter") (inc "aggregate" aggArg)]
def cornerArg := hi (r "aggregate"*at₃ "low" (r "u") (r "j") (r "c"))
  (r "aggregate"*at₃ "high" (r "u") (r "j") (r "c"))
def cornerCmd := block (aggCmd++[inc "worst" cornerArg])
def aggNames := ["a","aggregate"]
def cornerNames := ["a","aggregate","worst","j","c","f"]
def cornersCmd := times "j" (r "d") (times "c" (r "marks") (times "f" (r "S") cornerCmd))

def AtCoord (X : Data (Fin p.x.d)) (i : View.Coord (scale X)) (v : Point S) :=
  num v "j" = i.1.val ∧ num v "c" = (scale X).markNumber i.2.1 ∧ num v "f" = keyPos (scale X).shape i.2.2

theorem AtCoord.copy {names : List String} (g : AtCoord (p:=p) (rounded P p.x.snap) i₀ a)
    (f : Same a v names) (ok : ∀ s ∈ ["j","c","f"], s ∉ names) :
    AtCoord (p:=p) (rounded P p.x.snap) i₀ v :=
  ⟨(f.num _ (ok _ (by decide))).trans g.1,(f.num _ (ok _ (by decide))).trans g.2.1,
    (f.num _ (ok _ (by decide))).trans g.2.2⟩

theorem aggregateArg (g : Report p P level z ms r₀' c₀ a) (lab : num a "u" = hypNum l)
    (k : AtCoord (p:=p) (rounded P p.x.snap) i₀ a) (i : Fin ms.length) (idx : num a "a" = i.val) :
    (val a.mem aggArg:ℝ) = massAt ms r₀' l i * rowSlope ms i₀ i := by
  let X := rounded P p.x.snap
  have addr : val a.mem locExpr = coord X i₀ :=
    flattenAt (d:=r "j") (c:=r "c") (f:=r "f") (j:=i₀.1) (m:=i₀.2.1) (i:=i₀.2.2)
      g.const k.1 k.2.1 k.2.2
  change ((val a.mem selMass*cell a "2/slope" ⌊num a "a"⌋₊ ⌊val a.mem locExpr⌋₊:ℚ):ℝ) = _
  rw [idx,addr,Nat.floor_natCast,Nat.floor_natCast,Rat.cast_mul]
  exact congrArg₂ (· * ·) (g.selected (name:="u") idx lab) ((g.book.rows i).slope _ _ _)

theorem aggregateRun (h : Budget p (rounded P p.x.snap) (boardWidth p P level))
    (g : Report p P level z ms r₀' c₀ a) (lab : num a "u" = hypNum l)
    (k : AtCoord (p:=p) (rounded P p.x.snap) i₀ a) :
    ∃ v, Front p aggCmd a v ∧ Same a v aggNames ∧ (num v "aggregate":ℝ) = axisPay ms r₀' l i₀ := by
  let b := a.set "aggregate" 0
  have start : Same a b aggNames := (Same.refl _).set (by decide) _
  have count : ⌊val b.mem (r "numOuter")⌋₊ = ms.length := by
    rw [reg,start.num _ (by decide),g.book.count,Nat.floor_natCast]
  obtain ⟨v,go,fr,eq⟩ := series (p:=p) (l:=14) (s:="a") (t:="aggregate")
    (e:=aggArg) (boardWidth p P level) (Equiv.refl (Fin ms.length)) (by decide) count
    (g.size.trans h.fuel) g.size (h.cap (by decide)) (show (num b "aggregate":ℝ) = 0 from Rat.cast_zero)
    (Bits.zero.up (Nat.zero_le _)) (g.slopeTerm l i₀)
    (fun i u f h =>
      let same := start.trans f
      aggregateArg (g.copy same (by decide)) ((same.num _ (by decide)).trans lab)
        (k.copy same (by decide)) i h)
  rw [zero_add] at eq
  exact ⟨v,.cons (.set rfl (fit_zero _)) (.cons go .nil),start.trans fr,eq⟩

end FixedPoint.Online.Proof.Rational
