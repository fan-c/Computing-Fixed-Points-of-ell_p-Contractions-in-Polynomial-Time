import Machine.FnBins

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

def axisChange := block (openBins ++ [allBins,recount (r "j")])

set_option maxHeartbeats 1900000 in
theorem changeAxis (f : Same a v changeKeys) (axis : num v "j" = d.val)
    (data : Axis v d.val (z.axis d)) :
    ∃ u, Runs p axisChange v u ∧ Wall v u d.val changeKeys ∧
      Axis u d.val ((Pick.ticket c₀ l pick).fixed_push d) := by
  obtain ⟨b,split,f₁,tbl⟩ := splitAxis h old new (g.readTable f d) data axis (g.constants f).countN
  obtain ⟨u,run,f₂,after⟩ := binsRun h g old pick new (f.trans (f₁.same.more (by decide)))
    ((f₁.same.num _ (by decide)).trans axis) tbl
  have all := (f₁.more (d:=changeKeys) (by decide)).trans (f₂.more (by decide))
  have j := (f₂.same.num "j" (by decide)).trans ((f₁.same.num _ (by decide)).trans axis)
  have cap := (roomSize (boardWidth p P level) 0 new.len).trans (h.cap (by decide))
  obtain ⟨y,last,f₃,endData,total⟩ := newTotal after new.widths j
    (new.len.trans h.fuel) cap (axisDigit h d)
  exact ⟨y,(split.append (.cons run (.cons last .nil))).blockRun,all.trans (f₃.more (by decide)),
    endData.len,endData.edge,endData.ht,total.trans (new.integral _)⟩

omit h g old pick new

theorem Axis.keep {i : ℕ} {V : Profile} {names : List String} (data : Axis v i V)
    (f : Wall v u j names) (ne : i ≠ j) : Axis u i V := by
  have all (s : String) (h : s ∈ Slices.axisNames) (k : ℕ) := f.other s i k (.inr ⟨h,ne⟩)
  refine ⟨(all _ (by decide) _).trans data.count,?_,?_,?_⟩
  · intro i h;rw [all _ (by decide),data.edge _ h]
  · intro i h;rw [all _ (by decide),data.height _ h]
  rw [all _ (by decide),data.mass]

end FixedPoint.Online.Proof.Rational
