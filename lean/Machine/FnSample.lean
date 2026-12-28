import Machine.FnOther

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

open Slices
variable {d : Fin p.x.d} {e : (scale (rounded P p.x.snap)).Edge}
  {t : z.view.Ticket (scale (rounded P p.x.snap))}

variable {i : Fin ms.length} {s : Bool}

def binMiddle := (edge (r "j") (r "bin") + edge (r "j") (r "bin"+1))/2
def beginPay : List C := [set "sample" binMiddle,set "incidence" 0,set "resid" 0,set "other" otherExpr]
def sampleKeys := ["sample","incidence","resid","other"]

omit [NeZero p.x.d] in
theorem readMiddle {V : Profile} (axis : num v "j" = d.val) (bin : num v "bin" = k)
    (edge : ∀ i, i ≤ V.n → (cell v "2/edge" d.val i:ℝ) = V.edge i)
    (lt : k < V.n) : (val v.mem binMiddle:ℝ) = mid V k := by
  change (((cell v "2/edge" ⌊num v "j"⌋₊ ⌊num v "bin"⌋₊ +
    cell v "2/edge" ⌊num v "j"⌋₊ ⌊num v "bin"+1⌋₊)/2:ℚ):ℝ) = _
  rw [axis,bin,Nat.floor_natCast,Nat.floor_natCast,← Nat.cast_succ,Nat.floor_natCast,
    Rat.cast_div,Rat.cast_add,Rat.cast_ofNat,edge _ lt.le,edge _ lt];rfl

set_option maxHeartbeats 1800000 in
theorem startPay (h : Budget p (rounded P p.x.snap) (boardWidth p P level))
    (g : Ledger p P level z ms r₀' c₀ l a) (f : Same a v changeKeys)
    (ax : num v "j" = d.val) (sm : (val v.mem binMiddle:ℝ) = x)
    (width : Short ((boardWidth p P level).W 2) x) :
    ∃ u, Front p beginPay v u ∧ Same v u sampleKeys ∧ Site (p:=p) a u d x ∧
      num u "incidence" = 0 ∧ num u "resid" = 0 ∧
      (num u "other":ℝ) = flag (d = l.1 ∧ side (z.view.m d) x ≠ l.2) := by
  let b := ((v.set "sample" (val v.mem binMiddle)).set "incidence" 0).set "resid" 0
  have fr : Same v b sampleKeys :=
    (((Same.refl _).set (s:="sample") (by decide) _).set (s:="incidence") (by decide) _).set
      (by decide) _
  have pt : Site (p:=p) a b d x := ⟨f.trans (fr.more (by decide)),ax,sm⟩
  have other := otherEq g pt
  let u := b.set "other" (val b.mem otherExpr)
  have all : Same v u sampleKeys := fr.set (by decide) _
  exact ⟨u,.cons (setReal width (h.cap (by decide)) sm)
    (.cons (.set rfl (fit_zero _)) (.cons (.set rfl (fit_zero _))
      (.cons (setReal (flagWidth _ p.W) le_rfl other) .nil))),all,
        ⟨f.trans (all.more (by decide)),ax,sm⟩,rfl,rfl,other⟩

end FixedPoint.Online.Proof.Rational
