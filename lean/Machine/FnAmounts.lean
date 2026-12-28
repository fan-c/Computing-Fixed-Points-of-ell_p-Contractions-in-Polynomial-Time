import Machine.FnHits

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

def sideEdge (ms : List (boxGame p P level z).M)
    (d : Fin p.x.d) (i : Fin ms.length) (b : Bool) :=
  adjEdge ((ms.get i).index d) b

def amountAt (ms : List (boxGame p P level z).M) (r : List ℚ) (l : Hyp (Fin p.x.d))
    (d : Fin p.x.d) (x : ℝ) (i : Fin ms.length) (b : Bool) :=
  let e := sideEdge ms d i b
  post ms r l i * |(ms.get i).info.c d e| * z.view.error (scale (rounded P p.x.snap)) d e x

def rowAmount (ms : List (boxGame p P level z).M) (r : List ℚ) (l : Hyp (Fin p.x.d))
    (d : Fin p.x.d) (x : ℝ) (i : Fin ms.length) :=
  amountAt ms r l d x i false + amountAt ms r l d x i true

def through (ms : List (boxGame p P level z).M) (r : List ℚ) (l : Hyp (Fin p.x.d))
    (d : Fin p.x.d) (x : ℝ) (k : ℕ) :=
  partialSum Fin.val (rowAmount ms r l d x) k

theorem throughNext (ms : List (boxGame p P level z).M) (r : List ℚ) (l : Hyp (Fin p.x.d))
    (d : Fin p.x.d) (x : ℝ) (i : Fin ms.length) :
    through ms r l d x (i.val+1) =
      through ms r l d x i.val + rowAmount ms r l d x i :=
  partialNext Fin.val_injective _ i

set_option maxHeartbeats 1700000 in
theorem throughEnd (g : Final (boxGame p P level z) ms r₀' c₀) (pick : Pick.Minimum c₀ l)
    (d : Fin p.x.d) (x : ℝ) :
    through ms r₀' l d x ms.length = (Pick.ticket c₀ l pick).residual d x := by
  let s := scale (rounded P p.x.snap)
  let f := fun (i : Fin ms.length) e => |(ms.get i).info.c d e| * z.view.error s d e x
  have eq := postLaw g pick (fun _ u => ∑ e, |u.c d e| * z.view.error s d e x)
  dsimp only at eq
  rw [Law.sum] at eq
  simp only [Law.right] at eq
  rw [through,partialLast (fun i => i.isLt)]
  apply Eq.trans _ eq.symm
  apply sum_congr rfl
  intro i _
  let k := (ms.get i).index d
  have ex : ∑ e ∈ ({k.castSucc,k.succ} : Finset s.Edge), f i e = ∑ e, f i e := by
    apply sum_subset (subset_univ _)
    intro e _ out
    simp only [mem_insert,mem_singleton,not_or] at out
    unfold f
    rw [((ms.get i).info.signs d).2.2 _ out.1 out.2,abs_zero,zero_mul]
  change _ = post ms r₀' l i * ∑ e, f i e
  rw [← ex,sum_pair (adjDistinct k),mul_add,← mul_assoc,← mul_assoc]
  rfl

end FixedPoint.Online.Proof.Rational
