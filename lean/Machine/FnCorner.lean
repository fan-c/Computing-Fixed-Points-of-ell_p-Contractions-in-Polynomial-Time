import Machine.FnAggregate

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

theorem cornerValue (g : Report p P level z ms r₀' c₀ a) (lab : num a "u" = hypNum l)
    (k : AtCoord (p:=p) (rounded P p.x.snap) i₀ a)
    (e : (num a "aggregate":ℝ) = axisPay ms r₀' l i₀) :
    (val a.mem cornerArg:ℝ) = worstTerm ms r₀' l i₀ := by
  change ((max (num a "aggregate"*cube a "3/low" ⌊num a "u"⌋₊ ⌊num a "j"⌋₊ ⌊num a "c"⌋₊)
    (num a "aggregate"*cube a "3/high" ⌊num a "u"⌋₊ ⌊num a "j"⌋₊ ⌊num a "c"⌋₊):ℚ):ℝ) = _
  rw [lab,k.1,k.2.1,Nat.floor_natCast,Nat.floor_natCast,Nat.floor_natCast,Rat.cast_max,
    Rat.cast_mul,Rat.cast_mul,e]
  have f := g.book.base.faces l i₀.1 i₀.2.1
  exact congrArg₂ max (congrArg (axisPay ms r₀' l i₀*·) f.1)
    (congrArg (axisPay ms r₀' l i₀*·) f.2)

def CornerSum (ms : List (boxGame p P level z).M) (r : List ℚ) (l : Hyp (Fin p.x.d))
    (a : Point S) (j : ℕ) (v : Point S) :=
  Same a v cornerNames ∧ (num v "worst":ℝ) =
    initialPay ms r l + partialSum (coord (rounded P p.x.snap)) (worstTerm ms r l) j

theorem CornerSum.set {name : String} (g : CornerSum ms r₀' l a j v)
    (e : name ∈ ["j","c","f"]) (k : ℕ) : CornerSum ms r₀' l a j (v.set name k) := by
  have sub := (by decide : ∀ s ∈ ["j","c","f"], s ∈ cornerNames) _ e
  have ne := (by decide : ∀ s ∈ ["j","c","f"], "worst" ≠ s) _ e
  exact ⟨g.1.set sub _,by rw [Init.read_set,if_neg ne,g.2]⟩

theorem cornerStep (h : Budget p (rounded P p.x.snap) (boardWidth p P level))
    (g : Report p P level z ms r₀' c₀ a) (lab : num a "u" = hypNum l)
    (step : CornerSum ms r₀' l a (coord (rounded P p.x.snap) i₀) v)
    (k : AtCoord (p:=p) (rounded P p.x.snap) i₀ v) :
    ∃ y, Runs p cornerCmd v y ∧ CornerSum ms r₀' l a (coord (rounded P p.x.snap) i₀ + 1) y ∧
      num y "j" = num v "j" ∧ num y "c" = num v "c" := by
  let X := rounded P p.x.snap
  have f := g.copy step.1 (by decide)
  have id := (step.1.num _ (by decide)).trans lab
  obtain ⟨u,run,fr,val⟩ := aggregateRun h f id k
  have c := cornerValue (f.copy fr (by decide)) ((fr.num _ (by decide)).trans id)
    (k.copy fr (by decide)) val
  have eq : (Online.val u.mem (r "worst"+cornerArg):ℝ) =
      initialPay ms r₀' l + partialSum (coord X) (worstTerm ms r₀' l) (coord X i₀+1) := by
    change ((num u "worst"+Online.val u.mem cornerArg:ℚ):ℝ) = _
    rw [fr.num _ (by decide),Rat.cast_add,step.2,c,
      partialNext (ord:=coord X) (fun _ _ e => coordUnique X e) _ i₀,add_assoc]
  have last := setReal (s:="worst") (g.totalWidth h l _) (h.cap (by decide)) eq
  exact ⟨_,(run.append (.cons last .nil)).blockRun,
    ⟨(step.1.trans (fr.more (by decide))).set (by decide) _,eq⟩,fr.num _ (by decide),fr.num _ (by decide)⟩

end FixedPoint.Online.Proof.Rational
