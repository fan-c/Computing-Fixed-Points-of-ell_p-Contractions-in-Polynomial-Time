import Machine.FnRoundPay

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

set_option maxHeartbeats 1800000 in
theorem binPrize (pick : Pick.Minimum c₀ l)
    (f : Same a v changeKeys) (axis : num v "j" = d.val)
    (sample : (val v.mem binMiddle:ℝ) = x) (width : Short ((boardWidth p P level).W 2) x) :
    ∃ u, Front p payInit v u ∧ Same v u payTemps ∧
      (num u "prize":ℝ) = (Pick.ticket c₀ l pick).prize d x := by
  obtain ⟨b,go,fr,pt,inc,res,other⟩ := startPay h g f axis sample width
  obtain ⟨c,run,copy,hit,total⟩ := doRows h g old pick pt inc res
  have cf : Same v c payTemps :=
    (fr.more (by decide)).trans (copy.more (by decide))
  have result := awardEq g (f.trans (cf.more (by decide))) pick d x hit
    (by rw [copy.num "other" (by decide),other]) total
  have w := prizeWidth (Pick.ticket c₀ l pick) level d x
  exact ⟨_,go.append (.cons run (.cons (setReal w (h.cap (by decide)) result) .nil)),
    cf.set (by decide) _,result⟩

omit g old h

structure Paying (U V : Profile) (j k : ℕ) (v : Point S) : Prop where
  count : cell v "1/m" j 0 = V.n
  edge : ∀ i, i ≤ V.n → (cell v "2/edge" j i:ℝ) = V.edge i
  before : ∀ i, i < k → (cell v "2/u" j i:ℝ) = V.weight i
  after : ∀ i, k ≤ i → i < V.n → (cell v "2/u" j i:ℝ) = U.f (mid V i)

variable {U V : Profile} {names : List String}
theorem Paying.copy (c : Paying U V j k v) (f : Same v u names)
    (ok : ∀ s ∈ Slices.axisNames, s ∉ names) : Paying U V j k u :=
  ⟨(f.cell _ (ok _ (by decide)) _ _).trans c.count,
    fun i t => by rw [f.cell _ (ok _ (by decide)),c.edge _ t],
    fun i t => by rw [f.cell _ (ok _ (by decide)),c.before _ t],
    fun i l t => by rw [f.cell _ (ok _ (by decide)),c.after _ l t]⟩

theorem Paying.store (c : Paying U V j k v) (q : ℚ) (val : (q:ℝ) = V.weight k) :
    Paying U V j (k+1) (v.write ⟨"2/u",j,k,0⟩ q) := by
  refine ⟨by simp [afterWrite,c.count],fun i h => by simp [afterWrite,c.edge _ h],?_,?_⟩
  · intro i hi
    rcases (Nat.le_of_lt_succ hi).eq_or_lt with e|e
    · subst i;simp [afterWrite,val]
    simp [afterWrite,e.ne,c.before i e]
  intro i le lt
  simp [afterWrite,show i ≠ k by omega,c.after i (by omega) lt]

end FixedPoint.Online.Proof.Rational
