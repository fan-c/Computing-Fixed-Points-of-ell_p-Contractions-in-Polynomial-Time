import FixedPoint.OpCross
import FixedPoint.OpExtract

noncomputable section
open Finset
namespace FixedPoint.Tariff.Finite

open RatGame RatGame.View Can
variable {J : Type} [Fintype J] [Nonempty J] {P : Data J} {s : Scale (P.p-1) P.z}
  {b : Size} {R U : Ports}

open EAH
variable {d : State J} {w : View d} {grid : Bool}

def token (t : w.Move s) (R : Ports) :=
  Picked s t.index R × boundary t.info R × ∀ l, flag (t.label = l) ∈ₚ R

omit [Nonempty J] in
def slope (a : Frame b R s w) {c : J → s.Edge → ℝ} (v : ∀ j e, c j e ∈ₚ R)
    (j : J) (m : s.Mark) (i : s.shape.Key) :
    Can b R 55 (w.slope s c j m i) := by
  apply total (k:=53) a.fits.edge
  intro e
  have h := a.atTag j e (fun t => flag (t = m)) (fun t => (indexEq t m).up (by decide))
  exact h.test ((read (v j e)).mul (a.feature j e i)) zero

omit [Nonempty J] in
def offset (a : Frame b R s w) {c : J → s.Edge → ℝ} (v : ∀ j e, c j e ∈ₚ R) :
    Can b R 73 (D c (w.mean s)) :=
  total a.fits.dim fun j => total a.fits.edge fun e =>
    (read (v j e)).abs.mul (a.mean j e)

variable [DecidableEq J]

omit [Nonempty J] in
def boxes (a : Frame b R s w) (l : Hyp J) (i : Coord s) :
    Can b R 68 ((w.block s l).lo i) × Can b R 68 ((w.block s l).hi i) := by
  have x := indexEq (R:=R) (b:=b) i.1 l.1
  have p := a.scale i.1 i.2.1
  have m := a.med i.1
  have g := x.conj ((indexEq l.2 true).conj ((a.right i.1 i.2.1).lt m))
  have h := x.conj ((indexEq l.2 false).conj (m.lt (a.left i.1 i.2.1)))
  exact ⟨(g.test p two.neg).up (by decide),h.test p.neg two⟩

def outputRow (a : Frame b R s w) {x : Key s → ℝ} (v : Matrix s w x R)
    {k : J → Fin s.N} (p : Picked s k R) (t : w.Witness s k) (g : boundary t R) :
    let score := fun l => pairing t.c (w.table s x l)
    let m : w.Move s := ⟨(Scan.minimum score).val,k,t⟩
    Block b R 80 (record (w.rows s) token m) := by
  intro score m
  have y (l) : Can b R 5 (score l) :=
    total a.fits.dim fun j => total a.fits.edge fun e =>
      (read (g j e)).mul (read (v l j e))
  have label (l) : Can b R 8 (flag (m.label = l)) :=
    argmin a.fits.hyp score y (fun h => flag (h = l)) (fun i => indexEq i l)
  have r (i : Key s) : Can b R 56 ((w.rows s).g m i) :=
    (label i.1).test (slope a g i.2.1 i.2.2.1 i.2.2.2) zero
  have c : Can b R 74 ((w.rows s).c m) := (numeral 8 (by decide)).mul (offset a g)
  have z := (Block.all a.fits.hyp fun l => (label l).save).pair
    (c.save.pair (Block.all a.fits.coarse fun i => (r i).save))
  exact (z.up (l:=80) (by decide)).weaken fun _ h f =>
    ⟨⟨fun j => h (p j),fun j e => h (g j e),f.1⟩,f.2⟩

end FixedPoint.Tariff.Finite
