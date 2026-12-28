import FixedPoint.OpCoarse

noncomputable section
open Finset
namespace FixedPoint.Tariff.Finite

open RatGame RatGame.View Can
variable {J : Type} [Fintype J] [Nonempty J] {P : Data J} {s : Scale (P.p-1) P.z}
  {b : Size} {R U : Ports}

variable [DecidableEq J] {d : State J} {w : View d}

structure Chosen (b : Size) (R : Ports) (t : w.Ticket s) where
  size : Fintype.card t.A ≤ b.H
  weight : ∀ i, t.μ.w i ∈ₚ R
  coeff : ∀ i j e, t.c i j e ∈ₚ R
  indices : ∀ i j, ((t.k i j).val:ℝ) ∈ₚ R
  which : ∀ l, flag (t.label = l) ∈ₚ R

omit [DecidableEq J] in
theorem coord (g : Fits b s) : Fintype.card (Coord s) ≤ b.H := by
  apply le_trans _ g.coarse
  rw [View.dim,Fintype.card_prod (α:=Hyp J)]
  exact Nat.le_mul_of_pos_left _ (Fintype.card_pos (α:=Hyp J))

def condition (a : Frame b R s w) (z : w.Played s) (u : result token z R) :
    Block b R 91 (fun U => Chosen b U (w.select s z)) := by
  classical
  let ms := fun i : z.μ.Support => z.ms i.val
  let label := fun i => (ms i).label
  let π := z.μ.onSupport.marginal label
  let laws := z.μ.onSupport.given label
  let g := fun i => w.axisSlope s (ms i)
  let corner := fun l => (w.block s l).corner (fun c => (laws l).avg (fun i => g i c))
  let cost := fun l => (laws l).avg (fun i => w.payoff s (ms i) (corner l))
  let best := (One.Machine.minimum π.onSupport (fun l => cost l.val)).val.val
  have n : Fintype.card (Fin (steps s)) ≤ b.H := by simpa using a.fits.outside
  have m : Fintype.card z.μ.Support ≤ b.H := (Fintype.card_subtype_le _).trans n
  have h : Fintype.card π.Support ≤ b.H := (Fintype.card_subtype_le _).trans a.fits.hyp
  have part (l i) : Can b R 1 (z.μ.onSupport.part label l i) := by
    have e : Can b R 0 (flag (l = label i)) := by
      rw [eq_comm];exact read ((u.2 i.val).1.2.2 l)
    exact e.test (read (u.1 i.val)) zero
  have mass (l) : Can b R 3 (π.w l) := total m (part l)
  have law (l i) : Can b R 5 ((laws l).w i) := by
    unfold laws Law.given
    apply (zero.lt (mass l)).choose (l:=4)
    · intro q;rw [dif_pos q];exact (part l i).div (mass l)
    · intro q;rw [dif_neg q];exact (read (u.1 i.val)).up (by decide)
  have grad (i : z.μ.Support) (j : Coord s) : Can b R 55 (g i j) :=
    slope a (u.2 i.val).1.2.1 j.1 j.2.1 j.2.2
  have value (l j) : Can b R 69 (corner l j) :=
    (zero.le (avg (μ:=laws l) m (law l) (fun i => grad i j))).test
      (boxes a l j).2 (boxes a l j).1
  have pay (l i) : Can b R 75 (w.payoff s (ms i) (corner l)) := by
    rw [View.expand]
    exact (total (coord a.fits) (fun j => (grad i j).mul (value l j))).add
      ((numeral 8 (by decide)).mul (offset a (u.2 i.val).1.2.1))
  have prices (l) : Can b R 78 (cost l) := avg (μ:=laws l) m (law l) (pay l)
  have chosen (i) : Can b R 81 ((laws best).w i) :=
    minLaw h π.onSupport (fun l => cost l.val) (fun l => prices l.val)
      (fun l => (laws l.val).w i) (fun l => law l.val i)
  have indicator (j) : Can b R 81 (flag (best=j)) :=
    minLaw h π.onSupport (fun l => cost l.val) (fun l => prices l.val)
      (fun l => flag (l.val=j)) (fun l => indexEq l.val j)
  have mask := (Block.all n fun i => (zero.lt (read (b:=b) (u.1 i))).save).pair
    (Block.all a.fits.hyp fun l => (zero.lt (mass l)).save)
  have t := (Block.all m fun i => (chosen i).save.pair (zero.lt (chosen i)).save).pair
    ((Block.all a.fits.hyp fun i => (indicator i).save).pair mask)
  refine (t.up (l:=91) (by decide)).weaken ?_
  intro S sub r
  refine ⟨?_,fun i => (r.1 i.val).1,fun i j e => sub ((u.2 i.val.val).1.2.1 j e),
    fun i j => sub ((u.2 i.val.val).1.1 j),r.2.1⟩
  exact (Fintype.card_subtype_le _).trans m

end FixedPoint.Tariff.Finite
