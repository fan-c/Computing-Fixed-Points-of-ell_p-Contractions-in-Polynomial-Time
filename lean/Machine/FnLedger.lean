import Machine.FnAward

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

variable (g : Ledger p P level z ms r₀' c₀ l a) (f : Same a v changeKeys)
include g f

theorem Ledger.readRow (i : Fin ms.length) :
    StoredMove (rounded P p.x.snap) (boardWidth p P level) z.view v i.val (ms.get i) :=
  (g.report.book.rows i).copy (fun s e j k =>
    f.heap _ ((by decide : ∀ s ∈ savedKeys, s ∉ changeKeys) s e) _ j k)

theorem Ledger.readTable (d : Fin p.x.d) : Table (rounded P p.x.snap) (z.view.valid d) d.val v :=
  (g.report.book.base.full.1.2 d).copy (fun s e _ _ =>
    f.cell _ ((by decide : ∀ s ∈ arrays, s ∉ changeKeys) s e) _ _)

theorem Ledger.weight (i : Fin ms.length) : (cell v "1/posterior" i.val 0:ℝ) = post ms r₀' l i := by
  rw [f.cell _ (by decide),g.posterior]

theorem Ledger.constants : Constants p (rounded P p.x.snap) v :=
  g.report.const.frame f (by decide) (by decide)

theorem Ledger.rows : num v "numOuter" = ms.length :=
  (f.num _ (by decide)).trans g.report.book.count

omit g f

structure Site (a v : Point S) (d : Fin p.x.d) (x : ℝ) : Prop where
  same : Same a v changeKeys
  axis : num v "j" = d.val
  sample : (num v "sample":ℝ) = x

omit [NeZero p.x.d] in
theorem Site.more {names : List String} (h : Site (p:=p) a v d x)
    (e : Same v u names) (sub : ∀ s ∈ names, s ∈ changeKeys) (ok : "j" ∉ names)
    (no : "sample" ∉ names) : Site (p:=p) a u d x :=
  ⟨h.same.trans (e.more sub),(e.num _ ok).trans h.axis,
    (congrArg Rat.cast (e.num _ no)).trans h.sample⟩

end FixedPoint.Online.Proof.Rational
