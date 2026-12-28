import Machine.FnSpinProject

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

def turnSign := block [put₂ "chi" (r "j") (r "e") (-Finite.chi (r "j") (r "e")),set "again" 1]
def whenSmall := onlyIf threshold turnSign
def inspect := onlyIf trigger (block (projCmd ++ [whenSmall]))
def attempt := block [set "e" (r "i"+1),inspect]

theorem reverseSign (b : Bool) : Flip.sign (!b) = -Flip.sign b := by
  cases b <;> simp [Flip.sign]

set_option maxHeartbeats 1400000 in
theorem turn (g : Active p P level z ms q χ a) (axis : num a "j" = d.val)
    (edge : num a "e" = (t.val+1:ℕ)) :
    ∃ v, Runs p turnSign a v ∧ v.backend = a.backend ∧ num v "j" = d.val ∧
      num v "again" = 1 ∧ Active p P level z ms q (flip χ (d,t)) v := by
  let x := 0-cell a "2/chi" d.val (t.val+1)
  let b := a.write ⟨"2/chi",d.val,t.val+1,0⟩ x
  let y := b.set "again" 1
  have j : ⌊val a.mem (r "j")⌋₊ = d.val := by rw [reg,axis,Nat.floor_natCast]
  have e : ⌊val a.mem (r "e")⌋₊ = t.val+1 := by rw [reg,edge,Nat.floor_natCast]
  have c : val a.mem (-Finite.chi (r "j") (r "e")) = x := by
    change 0-cell a "2/chi" ⌊val a.mem (r "j")⌋₊ ⌊val a.mem (r "e")⌋₊ = _
    rw [j,e]
  have rev : (x:ℝ) = -Flip.sign (χ (d,t)) := by
    rw [show x = -cell a "2/chi" d.val (t.val+1) from zero_sub _,Rat.cast_neg]
    exact congrArg Neg.neg (g.table.signs (d,t))
  have small : bitsOK p.W x := by
    apply fits _ (Nat.zero_le _);rw [rev];exact (signWidth _).neg
  have run : Runs p turnSign a y :=
    (Runs.put (n:="2/chi") (k:=0) j e rfl c small).cons
      ((Runs.set (n:="again") (e:=1) (a:=b) rfl (fit_one _)).cons Runs.skip)
  have fr : Same a y ["2/chi","again"] :=
    ((Same.refl _).write (by decide) _ _ _).set (by decide) _
  refine ⟨y,run,rfl,axis,rfl,bookCopy g.book fr (by decide),g.space,g.outer,
    g.table.size,g.table.inside,fun i k => (g.table.values i k).copy fr (by decide),?_⟩
  rintro ⟨i,k⟩
  change (cell b "2/chi" i.val (k.val+1):ℝ) = _
  unfold b;rw [afterWrite,Flip.flip]
  by_cases same : (i,k)=(d,t)
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj same
    rw [if_pos (by simp),if_pos rfl,reverseSign,rev]
  rw [if_neg (by simpa [Fin.val_inj] using same),if_neg same]
  exact g.table.signs (i,k)

abbrev Allowed {J : Type} [Fintype J] [Nonempty J] [DecidableEq J] {X : Data J}
    {b : FixedPoint.State J} (w : View b) (q : View.Key (scale X) → ℝ)
    (χ : Interior (scale X) → Bool) (i : Interior (scale X)) :=
  Eligible (View.T (scale X)) (xi w (scale X) q) χ i

end FixedPoint.Online.Proof.Rational
