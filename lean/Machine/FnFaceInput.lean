import Machine.FnNormal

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

def projectionKeys := ["inner","1/G","1/point","2/lambda"] ++ pickKeys
structure FaceInput (p : Env S) [NeZero p.x.d] (P : Problem (Fin p.x.d)) (level : ℕ)
    (z : Bank (Design.scale (rounded P p.x.snap)) (n+1))
    (ms : List (boxGame p P level z).M) (q : View.Key (scale (rounded P p.x.snap)) → ℝ)
    (k : Fin p.x.d → Fin (scale (rounded P p.x.snap)).N)
    (x : Inner.Key (scale (rounded P p.x.snap)).shape → ℝ) (d : Fin p.x.d) (m : ℕ) (v : Point S) : Prop where
  base : Picked p P level z ms q k v
  index : num v "inner" = m
  site : Value p P level z k x d v
  stored : (cell v "1/G" d.val 0:ℝ) = Gval (p:=p) (rounded P p.x.snap) z.view k x d
  small : Short ((boardWidth p P level).W 9) (Gval (p:=p) (rounded P p.x.snap) z.view k x d)

theorem FaceInput.copy {names : List String} (g : FaceInput p P level z ms q k₁ x₁ d m a)
    (f : Same a v names) (ok : ∀ s ∈ projectionKeys, s ∉ names) :
    FaceInput p P level z ms q k₁ x₁ d m v :=
  ⟨g.base.copy f (fun s e => ok s (List.mem_append_right _ e)),(f.num _ (ok _ (by decide))).trans g.index,
    g.site.copy (f.cell _ (ok _ (by decide)) _ _) (fun _ => f.cell _ (ok _ (by decide)) _ _),
    (congrArg Rat.cast (f.cell _ (ok _ (by decide)) _ _)).trans g.stored,g.small⟩

def normalVal (X : Data (Fin p.x.d)) {b : FixedPoint.State (Fin p.x.d)} (w : View b)
    (k : Fin p.x.d → Fin (scale X).N) (x : Inner.Key (scale X).shape → ℝ) (j : Fin p.x.d) :=
  normalPart (X:=X) w k (point (scale X) w k x) (Gval (p:=p) X w k x) j

variable (g : FaceInput p P level z ms q k₁ x₁ d m a)
include g
theorem FaceInput.edge (axis : num a "j" = d.val) (s : Bool) :
    let C := cellAt (scale (rounded P p.x.snap)) z.view k₁ d
    (val a.mem (faceRead s):ℝ) = if s then C.b else C.a := by
  intro C
  have k := (g.base.keys d).1
  have f := g.base.book.base.full.1.2 d
  cases s
  · change (cell a "2/fine" ⌊num a "j"⌋₊ ⌊cell a "1/chosen" ⌊num a "j"⌋₊ 0⌋₊:ℝ) = _
    rw [axis,Nat.floor_natCast,k,Nat.floor_natCast];exact f.fine (k₁ d).castSucc
  change (cell a "2/fine" ⌊num a "j"⌋₊ ⌊cell a "1/chosen" ⌊num a "j"⌋₊ 0+1⌋₊:ℝ) = _
  rw [axis,Nat.floor_natCast,k,← Nat.cast_succ,Nat.floor_natCast];exact f.fine (k₁ d).succ

theorem FaceInput.read (axis : num a "j" = d.val) :
    (val a.mem readPoint:ℝ) = point (scale (rounded P p.x.snap)) z.view k₁ x₁ d := by
  change (cell a "1/point" ⌊num a "j"⌋₊ 0:ℝ) = _
  rw [axis,Nat.floor_natCast,g.site.point]

theorem FaceInput.narrow :
    Short ((boardWidth p P level).W 9) (normalVal (p:=p) (rounded P p.x.snap) z.view k₁ x₁ d) :=
  normalWidth (z.view.proper (scale (rounded P p.x.snap)) k₁ d) g.small

end FixedPoint.Online.Proof.Rational
