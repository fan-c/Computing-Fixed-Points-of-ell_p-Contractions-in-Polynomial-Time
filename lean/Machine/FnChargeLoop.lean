import Machine.FnPayRow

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

variable (h : Budget p (rounded P p.x.snap) (boardWidth p P level))
    (g : Ledger p P level z ms r₀' c₀ l a)
    (old : Measured (rounded P p.x.snap) (z.axis d) ((boardWidth p P level).W 0))
include h g old

def scanReward := times "a" (r "numOuter") checkRow

set_option maxHeartbeats 1700000 in
theorem doRows (pick : Pick.Minimum c₀ l) (pt : Site (p:=p) a v d x)
    (cur : num v "incidence" = 0) (current : num v "resid" = 0) :
    let t := Pick.ticket c₀ l pick
    ∃ u, Runs p scanReward v u ∧ Same v u chargeKeys ∧
      (num u "incidence":ℝ) = flag (∃ i, t.inc i d x) ∧
      (num u "resid":ℝ) = t.residual d x := by
  intro t
  let I (k : ℕ) (u : Point S) := Same v u chargeKeys ∧
    (num u "incidence":ℝ) = flag (touched ms r₀' l d x k) ∧
    (num u "resid":ℝ) = through ms r₀' l d x k
  have init : I 0 v := by
    refine ⟨.refl _,?_,?_⟩
    · rw [cur,Rat.cast_zero,flag_no];simp [touched]
    rw [current,Rat.cast_zero,through,partialFirst]
  have len : ⌊val v.mem (r "numOuter")⌋₊ = ms.length := by
    rw [reg,g.rows pt.same,Nat.floor_natCast]
  have body (j : ℕ) (hj : j < ms.length) (u : Point S) (pre : I j u) :
      ∃ y, Runs p checkRow (u.set "a" j) y ∧ I (j+1) y := by
    have a₀ : Same v (u.set "a" j) chargeKeys := pre.1.set (by decide) _
    obtain ⟨y,run,f,inc,res⟩ := doRow (i:=⟨j,hj⟩) h g old
      (pt.more a₀ (by decide) (by decide) (by decide)) rfl pre.2.1 pre.2.2
    exact ⟨y,run,a₀.trans f,inc,res⟩
  obtain ⟨u,go,fr,inc,res⟩ := iterate (R:=I) (s:="a") len
    (g.report.size.trans h.fuel) init body
  exact ⟨u,go,fr,inc.trans (congrArg flag (propext (touchedEq g.report.final pick d x))),
    res.trans (throughEnd g.report.final pick d x)⟩

end FixedPoint.Online.Proof.Rational
