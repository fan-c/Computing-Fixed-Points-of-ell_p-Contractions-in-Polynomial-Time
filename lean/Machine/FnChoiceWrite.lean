import Machine.FnPool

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

open Flip
variable {d : Fin p.x.d} {t : Fin ((scale (rounded P p.x.snap)).N-1)}

variable {k₀ : Fin (scale (rounded P p.x.snap)).N}

def chosenAt (a : Point S) (n j k : ℕ) :=
  cell a "1/chosen" j 0 = k ∧ cell a "2/key" n j = k

theorem chosenCopy {names : List String} (r : chosenAt a n j k) (f : Same a v names)
    (a₀ : "1/chosen" ∉ names) (a₁ : "2/key" ∉ names) : chosenAt v n j k :=
  ⟨(f.cell _ a₀ _ _).trans r.1,(f.cell _ a₁ _ _).trans r.2⟩

def recordKeys := ["1/chosen","2/key","found"]

theorem Mixture.recordKey (g : Mixture p P level z ms q χ a) (f : Same a v recordKeys)
    (old : ∀ i, i < ms.length → ∀ s ∈ savedKeys, ∀ j k, cube v s i j k = cube a s i j k) :
    Mixture p P level z ms q χ v :=
  ⟨⟨⟨g.play.book.base.copy f (by decide),(f.num _ (by decide)).trans g.play.book.count,
       fun i => (g.play.book.rows i).copy (old i.val i.isLt)⟩,g.play.space,
    (f.num _ (by decide)).trans g.play.outer,g.play.table.size,g.play.table.inside,
    fun d e => (g.play.table.values d e).copy f (by decide),
    fun i => (congrArg Rat.cast (f.cell _ (by decide) _ _)).trans (g.play.table.signs i)⟩,
    g.weights.copy f (by decide) (by decide)⟩

structure Recorded (a v : Point S) (n j k : ℕ) : Prop where
  back : v.backend = a.backend
  flag : num v "found" = 1
  current : chosenAt v n j k
  prev : ∀ i s, i < j → chosenAt a n i s → chosenAt v n i s

theorem choiceWrite (h : Budget p (rounded P p.x.snap) (boardWidth p P level))
    (g : Mixture p P level z ms q χ a) (axis : num a "j" = d.val) (i : num a "i" = k₀.val) :
    ∃ v, Runs p saveChoice a v ∧ Mixture p P level z ms q χ v ∧ Recorded a v ms.length d.val k₀.val := by
  let b := a.write ⟨"1/chosen",d.val,0,0⟩ k₀.val
  let c := b.write ⟨"2/key",ms.length,d.val,0⟩ k₀.val
  let y := c.set "found" 1
  have a₁ : ⌊val a.mem (r "j")⌋₊ = d.val := by rw [reg,axis,Nat.floor_natCast]
  have a₂ : ⌊val b.mem (r "outer")⌋₊ = ms.length := by
    change ⌊num a "outer"⌋₊=ms.length;rw [g.play.outer,Nat.floor_natCast]
  have room := (Tariff.Finite.fits (rounded P p.x.snap)).edges.trans h.digit
  have small := fit_nat (p:=p) (n:=k₀.val) (by omega)
  have run : Runs p saveChoice a y :=
    Runs.cons (.put a₁ rfl rfl i small) (Runs.cons (.put a₂ a₁ rfl i small)
      (Runs.cons (.set rfl (fit_one _)) Runs.skip))
  have f : Same a y recordKeys :=
    (((Same.refl _).write (by decide) _ _ _).write (by decide) _ _ _).set (by decide) _
  refine ⟨y,run,g.recordKey f ?_,rfl,rfl,?_,?_⟩
  · intro i lt s e j k
    have ne : s ≠ "1/chosen" ∧ s ≠ "found" :=
      (by decide : ∀ s ∈ savedKeys, s ≠ "1/chosen" ∧ s ≠ "found") s e
    change cube (c.write ⟨"found",0,0,0⟩ 1) _ _ _ _ = _
    unfold c b;simp [cubeAfter,ne.1,ne.2,lt.ne]
  · simp [chosenAt,y,c,b,afterSet,afterWrite]
  intro i s lt old
  simpa [chosenAt,y,c,b,afterSet,afterWrite,lt.ne] using old

end FixedPoint.Online.Proof.Rational
