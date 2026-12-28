import Machine.FnBinStep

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

variable (pick : Pick.Minimum c₀ l)
    (new : Measured (rounded P p.x.snap) ((Pick.ticket c₀ l pick).fixed_push d) ((boardWidth p P level).W 0))
include pick new

def allBins := times "bin" (Online.m (r "j")) Finite.reward

set_option maxHeartbeats 2000000 in
theorem binsRun (f : Same a v changeKeys) (axis : num v "j" = d.val)
    (data : SplitReads v d.val (z.axis d) ((Pick.ticket c₀ l pick).fixed_push d)) :
    ∃ u, Runs p allBins v u ∧ Wall v u d.val payKeys ∧ Slices.Reads u d.val new.curve := by
  let V := (Pick.ticket c₀ l pick).fixed_push d
  let I (k : ℕ) (u : Point S) :=
    Wall v u d.val payKeys ∧ Paying (z.axis d) V d.val k u
  have init : I 0 v := ⟨.refl _,data.count,data.edge,by simp,fun _ _ e => data.height _ e⟩
  have len : ⌊val v.mem (Online.m (r "j"))⌋₊ = V.n := by
    change ⌊cell v "1/m" ⌊num v "j"⌋₊ 0⌋₊ = _
    rw [axis,Nat.floor_natCast,data.count,Nat.floor_natCast]
  have body (k : ℕ) (lt : k < V.n) (u : Point S) (pre : I k u) :
      ∃ y, Runs p Finite.reward (u.set "bin" k) y ∧ I (k+1) y := by
    have fr : Wall v (u.set "bin" k) d.val payKeys := pre.1.set (by decide) (by decide) _
    have sm : Same u (u.set "bin" k) ["bin"] := (Same.refl _).set (by decide) _
    obtain ⟨y,run,wall,out⟩ := payBin h g old pick new (f.trans (fr.same.more (by decide)))
      ((fr.same.num _ (by decide)).trans axis) rfl (pre.2.copy sm (by decide)) lt
    exact ⟨y,run,fr.trans wall,out⟩
  obtain ⟨u,go,wall,c⟩ := iterate (s:="bin") (R:=I) len (new.len.trans h.fuel) init body
  exact ⟨u,go,wall,c.count,c.edge,c.before⟩

end FixedPoint.Online.Proof.Rational
