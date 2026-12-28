import Machine.FnFaceWire

noncomputable section
namespace FixedPoint.Online.Proof.Rational
open Bits Cells Selection RatGame
variable {S : Type} {p : Env S} {a v u : Point S} {m n i j k w : ℕ}
  {b : Tariff.Size} {D : Band b} {x y r₀ : ℝ}

open Design
variable [NeZero p.x.d] {P : Problem (Fin p.x.d)} {level : ℕ}
  {z : Bank (Design.scale (rounded P p.x.snap)) (n+1)}

open Games Dialog

abbrev gameBoard (p : Env S) [NeZero p.x.d] (P : Problem (Fin p.x.d)) (level : ℕ) :=
  board p P level (orders (rounded P p.x.snap))

abbrev boxGame (p : Env S) [NeZero p.x.d] (P : Problem (Fin p.x.d)) (level : ℕ)
    (z : Bank (Design.scale (rounded P p.x.snap)) (n+1)) :=
  coarse z.view (gameBoard p P level)

theorem opening (h : Budget p (rounded P p.x.snap) (boardWidth p P level))
    (ok : Game.Ready z)
    (f : Filled (rounded P p.x.snap) z.view a (faceCount (rounded P p.x.snap)) v) :
    Opening (boxGame p P level z) (data v.mem (2+2*nc (rounded P p.x.snap))) := by
  let X := rounded P p.x.snap
  refine ⟨?_,?_,?_,?_,?_,openingSize h (gameSize (p:=p) P level) ok⟩
  · simp only [data,List.length_map,List.length_range];rfl
  · rw [readPacket (by omega)];exact f.dim
  · rw [readPacket (by omega)];exact f.fee
  · intro i
    have hi : i.val < nc (rounded P p.x.snap) := i.isLt
    rw [readPacket (by omega)];exact (f.written i).1
  intro i
  have hi : i.val < nc (rounded P p.x.snap) := i.isLt
  change (Check.part _ (2+nc (rounded P p.x.snap)+i.val):ℝ) = _
  rw [readPacket (by omega)];exact (f.written i).2

def fullKeys := "3/feature" :: protect
theorem fullCopy {names : List String} (g : Full p P level n z a) (f : Same a v names)
    (ok : ∀ s ∈ fullKeys, s ∉ names) : Full p P level n z v :=
  ⟨g.1.copy f (fun s e => ok s (List.mem_cons_of_mem _ e)),
    fun d e => featureCopy (g.2 d e)
      (fun _ => f.heap _ (ok _ (by decide)) _ _ _)⟩

structure Opened (p : Env S) [NeZero p.x.d] (P : Problem (Fin p.x.d)) (level : ℕ)
    (z : Bank (Design.scale (rounded P p.x.snap)) (n+1)) (v : Point S) : Prop where
  full : Full p P level n z v
  faces : ∀ l d t, let X := rounded P p.x.snap
    (slot (X:=X) v "3/low" l d t:ℝ) = loFace (X:=X) (scale X) z.view l d t ∧
    (slot (X:=X) v "3/high" l d t:ℝ) = hiFace (X:=X) (scale X) z.view l d t

def openKeys := "3/low" :: "3/high" :: fullKeys
theorem Opened.copy {names : List String} (g : Opened p P level z a) (f : Same a v names)
    (ok : ∀ s ∈ openKeys, s ∉ names) : Opened p P level z v :=
  ⟨fullCopy g.full f (fun s e => ok s (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ e))),
    fun l d t => ⟨(congrArg Rat.cast (f.heap "3/low" (ok _ (by decide)) _ _ _)).trans
      (g.faces l d t).1,(congrArg Rat.cast (f.heap "3/high" (ok _ (by decide)) _ _ _)).trans
      (g.faces l d t).2⟩⟩

end FixedPoint.Online.Proof.Rational
