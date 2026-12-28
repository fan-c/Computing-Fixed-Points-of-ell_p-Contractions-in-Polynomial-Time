import Machine.FnConditional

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

def initialPay (ms : List (boxGame p P level z).M) (r : List ℚ) (l : Hyp (Fin p.x.d)) :=
  groupAvg ms r l (boxGame p P level z).U.c

def axisPay (ms : List (boxGame p P level z).M) (r : List ℚ) (l : Hyp (Fin p.x.d))
    (i : View.Coord (scale (rounded P p.x.snap))) :=
  groupAvg ms r l (fun m => z.view.axisSlope (scale (rounded P p.x.snap)) m i)

def worstTerm (ms : List (boxGame p P level z).M) (r : List ℚ) (l : Hyp (Fin p.x.d))
    (i : View.Coord (scale (rounded P p.x.snap))) :=
  let B := z.view.block (scale (rounded P p.x.snap)) l
  max (axisPay ms r l i * B.lo i) (axisPay ms r l i * B.hi i)

def worstPay (ms : List (boxGame p P level z).M) (r : List ℚ) (l : Hyp (Fin p.x.d)) :=
  initialPay ms r l + ∑ i, worstTerm ms r l i

theorem maxCorner {A : Type} (B : EAH.Box A) (u : A → ℝ) (i : A)
    (order : B.lo i ≤ B.hi i) {m : ℝ} (pos : 0 ≤ m) :
    max (m*u i*B.lo i) (m*u i*B.hi i) = m*(u i*B.corner u i) := by
  rw [← mul_assoc,EAH.Box.corner]
  split
  · next h => exact max_eq_right (mul_le_mul_of_nonneg_left order (mul_nonneg pos h))
  next h => exact max_eq_left (mul_le_mul_of_nonpos_left order
    (mul_nonpos_of_nonneg_of_nonpos pos (le_of_not_ge h)))

set_option maxHeartbeats 1300000 in
theorem worstIdentity {r : List ℚ} (g : Final (boxGame p P level z) ms r c₀)
    (l : Hyp (Fin p.x.d)) :
    worstPay ms r l = (Pick.labels c₀).w l * Pick.cost c₀ l := by
  let X := rounded P p.x.snap
  let law := subLaw c₀ l
  let F := fun j : c₀.μ.Support => c₀.ms j.val
  let A := fun i => law.avg (fun j => z.view.axisSlope (scale X) (F j) i)
  let C := (z.view.block (scale X) l).corner A
  let u := (Pick.labels c₀).w l
  have eq : Pick.cost c₀ l =
      (∑ i, A i*C i) + law.avg (fun j => (boxGame p P level z).U.c (F j)) := by
    change law.avg (fun j => z.view.payoff (scale X) (F j) C) = _
    simp only [View.expand,Law.add,Law.sum,Law.right];rfl
  have head : initialPay ms r l = u * law.avg (fun j => (boxGame p P level z).U.c (F j)) :=
    (groupIdentity g l _).symm
  rw [worstPay,head,eq,mul_add,add_comm,mul_sum]
  refine congrArg (· + _) (sum_congr rfl ?_)
  intro i _
  have ax : axisPay ms r l i = u*A i :=
    (groupIdentity g l (fun m => z.view.axisSlope (scale X) m i)).symm
  unfold worstTerm
  rw [ax]
  exact maxCorner _ _ _ (z.view.limits (scale X) l i).2.1 ((Pick.labels c₀).pos l)

end FixedPoint.Online.Proof.Rational
