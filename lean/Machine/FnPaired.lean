import Machine.FnMixFold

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

def pairedKeys := ["3/coef","j","a","minus","plus"]
def staticKeys := ["1/chosen","2/key","outer","3/readout","numOuter"] ++ openKeys

theorem refreshPicked {names : List String} (g : Picked p P level z ms q k₁ a)
    (f : Same a v names) (ok : ∀ s ∈ staticKeys, s ∉ names)
    (old : ∀ i < ms.length, ∀ s ∈ savedKeys, ∀ j k, cube v s i j k = cube a s i j k) :
    Picked p P level z ms q k₁ v :=
  ⟨⟨g.book.base.copy f (fun s e => ok s (List.mem_append_right _ e)),
    (f.num _ (ok _ (by decide))).trans g.book.count,
    fun i => (g.book.rows i).copy (old i.val i.isLt)⟩,g.room,(f.num _ (ok _ (by decide))).trans g.outer,
    g.size,fun d e l => (congrArg Rat.cast (f.heap _ (ok _ (by decide)) _ _ _)).trans (g.raw d e l),
    fun d => chosenCopy (g.keys d) f (ok _ (by decide)) (ok _ (by decide))⟩

def binSlot (v : Point S) (m j : ℕ) (s : Bool) := cube v "3/coef" m j (if s then 1 else 0)
def storePair := [put₃ "coef" (r "outer") (r "j") 0 (r "minus"),
  put₃ "coef" (r "outer") (r "j") 1 (r "plus")]
def makePair := block ([set "minus" 0,set "plus" 0,binLoop] ++ storePair)

structure Paired (p : Env S) [NeZero p.x.d] (P : Problem (Fin p.x.d)) (level : ℕ)
    (z : Bank (Design.scale (rounded P p.x.snap)) (n+1))
    (ms : List (boxGame p P level z).M) (q : View.Key (scale (rounded P p.x.snap)) → ℝ)
    (k : Fin p.x.d → Fin (scale (rounded P p.x.snap)).N)
    (w : z.view.Witness (scale (rounded P p.x.snap)) k) (v : Point S) : Prop where
  base : Picked p P level z ms q k v
  entries : ∀ (d : Fin p.x.d) s, (binSlot v ms.length d.val s:ℝ) = w.c d (adjEdge (k d) s)
  width : ∀ d e, Short ((boardWidth p P level).W 12) (w.c d e)

structure PairingAt (p : Env S) [NeZero p.x.d] (P : Problem (Fin p.x.d)) (level : ℕ)
    (z : Bank (Design.scale (rounded P p.x.snap)) (n+1))
    (k : Fin p.x.d → Fin (scale (rounded P p.x.snap)).N)
    (w : z.view.Witness (scale (rounded P p.x.snap)) k)
    (m : ℕ) (a : Point S) (i : ℕ) (v : Point S) : Prop where
  same : Same a v pairedKeys
  old : ∀ t < m, ∀ s ∈ savedKeys, ∀ j k, cube v s t j k = cube a s t j k
  entries : ∀ d : Fin p.x.d, d.val < i → ∀ s,
    (binSlot v m d.val s:ℝ) = w.c d (adjEdge (k d) s)

theorem binEq (f : Same a v pairedKeys) (s : Bool) : mixTerm v j s i = mixTerm a j s i := by
  unfold mixTerm;rw [f.reply,f.cell _ (by decide)]

end FixedPoint.Online.Proof.Rational
