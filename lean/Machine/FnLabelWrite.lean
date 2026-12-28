import Machine.FnLabelCost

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

variable {k₁ : Fin p.x.d → Fin (scale (rounded P p.x.snap)).N} {d : Fin p.x.d}
  {x₁ : Inner.Key (scale (rounded P p.x.snap)).shape → ℝ}

open Check
variable {ts : List (innerBox p P level z k₁).M}

variable {cert : (innerBox p P level z k₁).Cert} {wit : z.view.Witness (scale (rounded P p.x.snap)) k₁}

variable {l h₀ : Hyp (Fin p.x.d)}
  {t : (scale (rounded P p.x.snap)).Mark}
  {u₀ : (scale (rounded P p.x.snap)).shape.Key}

def improvement := either (eq (r "u") 0) (lt (r "cost") (r "bestCost"))
def saveBest := block [set "bestCost" (r "cost"),put "label" (r "outer") (r "u")]
def labelCmd := block (costCmd++[onlyIf improvement saveBest])

theorem Gradient.copy {names : List String} (g : Gradient p P level z ms q k₁ wit a)
    (f : Same a v names) (ok : ∀ s ∈ pickKeys, s ∉ names) : Gradient p P level z ms q k₁ wit v :=
  ⟨g.pair.copy f ok,(congrArg Rat.cast (f.cell _ (ok _ (by decide)) _ _)).trans g.offset,
    fun c => (congrArg Rat.cast (f.cell _ (ok _ (by decide)) _ _)).trans (g.slope c),g.size⟩

omit [NeZero p.x.d] in
theorem improvementIff (g : num a "u" = hypNum l) :
    val a.mem improvement = 1 ↔ hypNum l=0 ∨ (num a "cost":ℝ) < num a "bestCost" := by
  rw [improvement,testOr,testEq,testLt,reg,g]
  change (hypNum l:ℚ)=0 ∨ _ ↔ _
  rw [Nat.cast_eq_zero,reg,reg]

def rating (w : z.view.Witness (scale (rounded P p.x.snap)) k₁)
    (q : View.Key (scale (rounded P p.x.snap)) → ℝ) (l : Hyp (Fin p.x.d)) :=
  pairing w.c (z.view.table (scale (rounded P p.x.snap)) q l)

def Leads (w : z.view.Witness (scale (rounded P p.x.snap)) k₁)
    (q : View.Key (scale (rounded P p.x.snap)) → ℝ) (m i : ℕ) (v : Point S) :=
  0 < i → ∃ l, cell v "1/label" m 0 = hypNum l ∧ (num v "bestCost":ℝ) = rating w q l ∧
    ∀ j, hypNum j < i → rating w q l ≤ rating w q j

theorem Leads.copy {names : List String} (g : Leads wit q m i a)
    (f : Same a v names) (b : "bestCost" ∉ names) (y : "1/label" ∉ names) :
    Leads wit q m i v := by
  intro hi
  obtain ⟨l,k,z,e⟩ := g hi
  exact ⟨l,(f.cell _ y _ _).trans k,(congrArg Rat.cast (f.num _ b)).trans z,e⟩

theorem saveLabel (h : Budget p (rounded P p.x.snap) (boardWidth p P level))
    (g : Gradient p P level z ms q k₁ wit a)
    (lab : num a "u" = hypNum l) (cost : (num a "cost":ℝ) = rating wit q l) :
    ∃ v, Runs p saveBest a v ∧ v.backend = a.backend ∧ Gradient p P level z ms q k₁ wit v ∧
      cell v "1/label" ms.length 0 = hypNum l ∧ (num v "bestCost":ℝ) = rating wit q l := by
  let b := a.set "bestCost" (num a "cost")
  let v := b.write ⟨"1/label",ms.length,0,0⟩ (hypNum l)
  have fb : Same a b ["bestCost"] := (Same.refl _).set (by decide) _
  have gr := g.copy fb (by decide)
  have width := g.pair.costSize l (Fintype.card (Hyp (Fin p.x.d)))
  rw [costEq] at width
  have limit := (hypBound l).le.trans ((sideCount (rounded P p.x.snap)).trans h.digit)
  have idx : ⌊val b.mem (r "outer")⌋₊ = ms.length := by
    rw [reg,gr.pair.base.outer,Nat.floor_natCast]
  have rn : Runs p saveBest a v := Runs.cons (.set rfl (store (h.cap (by decide)) width cost))
    (Runs.cons (.put idx rfl rfl lab (fit_nat limit)) .skip)
  exact ⟨v,rn,rfl,⟨gr.pair.write (by decide) _ _,gr.offset,gr.slope,gr.size⟩,
    by unfold v;rw [afterWrite,if_pos (by simp)],cost⟩

end FixedPoint.Online.Proof.Rational
