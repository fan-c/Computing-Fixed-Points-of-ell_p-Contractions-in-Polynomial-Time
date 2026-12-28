import Machine.FnPairedFrame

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

def addAt (X : Data (Fin p.x.d)) {b : FixedPoint.State (Fin p.x.d)}
    (w : View b) (k : Fin p.x.d → Fin (scale X).N) (l : Hyp (Fin p.x.d))
    (t : (scale X).shape.Key) : View.Coord (scale X) :=
  (l.1,w.tag (scale X) l.1 (endpoint (X:=X) k l),t)

def cutValue (w : z.view.Witness (scale (rounded P p.x.snap)) k₁) (l : Hyp (Fin p.x.d))
    (i : ℕ) (c : View.Coord (scale (rounded P p.x.snap))) :=
  tally (slopePart w c) (hypNum l) +
    (if keyPos (scale (rounded P p.x.snap)).shape c.2.2 < i then slopePart w c l else 0)

def tableEntry (X : Data (Fin p.x.d)) (a : Point S) (m : ℕ) (i : View.Coord (scale X)) :=
  cell a "2/slope" m (coord X i)

structure Slopes (p : Env S) [NeZero p.x.d] (P : Problem (Fin p.x.d)) (level : ℕ)
    (z : Bank (Design.scale (rounded P p.x.snap)) (n+1))
    (ms : List (boxGame p P level z).M) (q : View.Key (scale (rounded P p.x.snap)) → ℝ)
    (k : Fin p.x.d → Fin (scale (rounded P p.x.snap)).N)
    (w : z.view.Witness (scale (rounded P p.x.snap)) k)
    (a : Point S) (i : ℕ) (v : Point S) : Prop where
  pair : Paired p P level z ms q k w v
  state : v.backend = a.backend
  error : (num v "err":ℝ) = tally (offsetPart w) i
  slots : ∀ c, (tableEntry (p:=p) (rounded P p.x.snap) v ms.length c:ℝ) = tally (slopePart w c) i

structure Adding (p : Env S) [NeZero p.x.d] (P : Problem (Fin p.x.d)) (level : ℕ)
    (z : Bank (Design.scale (rounded P p.x.snap)) (n+1))
    (ms : List (boxGame p P level z).M) (q : View.Key (scale (rounded P p.x.snap)) → ℝ)
    (k : Fin p.x.d → Fin (scale (rounded P p.x.snap)).N)
    (w : z.view.Witness (scale (rounded P p.x.snap)) k)
    (a : Point S) (l : Hyp (Fin p.x.d)) (i : ℕ) (v : Point S) : Prop where
  pair : Paired p P level z ms q k w v
  state : v.backend = a.backend
  error : (num v "err":ℝ) = tally (offsetPart w) (hypNum l+1)
  axis : num v "j" = l.1.val
  edge : num v "e" = (adjEdge (k l.1) l.2).val
  tag : let X := rounded P p.x.snap
    num v "c" = (scale X).markNumber (z.view.tag (scale X) l.1 (adjEdge (k l.1) l.2))
  coeff : (num v "co":ℝ) = w.c l.1 (adjEdge (k l.1) l.2)
  slots : ∀ c, (tableEntry (p:=p) (rounded P p.x.snap) v ms.length c:ℝ) = cutValue w l i c

theorem Slopes.set {name : String} (g : Slopes p P level z ms q k₁ wit a i v)
    (ok : name ∈ ["j","side"]) (x : ℚ) : Slopes p P level z ms q k₁ wit a i (v.set name x) := by
  have f : Same v (v.set name x) ["j","side"] := (Same.refl _).set ok _
  exact ⟨g.pair.copy f (by decide),g.state,(congrArg Rat.cast (f.num _ (by decide))).trans g.error,
    fun c => (congrArg Rat.cast (f.cell _ (by decide) _ _)).trans (g.slots c)⟩

theorem Adding.finish (g : Adding p P level z ms q k₁ wit a l
    (dim (scale (rounded P p.x.snap)).shape) v) :
    Slopes p P level z ms q k₁ wit a (hypNum l+1) v := by
  refine ⟨g.pair,g.state,g.error,fun c => ?_⟩
  rw [g.slots,cutValue,if_pos (key_bound _),tallyNext]

end FixedPoint.Online.Proof.Rational
