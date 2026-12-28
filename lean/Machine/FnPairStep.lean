import Machine.FnPaired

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

set_option maxHeartbeats 2400000 in
theorem pairStep (h : Budget p (rounded P p.x.snap) (boardWidth p P level))
    (g : Trials p P level z ms q k₁ ts a)
    (f : Final (innerBox p P level z k₁) ts a.mem.reply cert)
    (r₀ : PairingAt p P level z k₁ (boundary z.view (gameBoard p P level) k₁ cert)
      ms.length a d.val v) :
    ∃ y, Runs p makePair (v.set "j" d.val) y ∧
      PairingAt p P level z k₁ (boundary z.view (gameBoard p P level) k₁ cert)
        ms.length a (d.val+1) y := by
  let B := boardWidth p P level
  let w := boundary z.view (gameBoard p P level) k₁ cert
  let b := v.set "j" d.val
  have fb : Same a b pairedKeys := r₀.same.set (by decide) _
  have cap := f.num.trans (innerBox p P level z k₁).steps
  have terms (s : Bool) (i : Fin ts.length) : Short (64*B.W 11) (mixTerm b d.val s i.val) := by
    rw [binEq fb];exact mixTermWidth g f d s i
  obtain ⟨u,rn,fr,sums⟩ := binRun B (show num b "j" = d.val from rfl)
    ((fb.num _ (by decide)).trans g.count) cap (cap.trans h.fuel) (h.cap (by decide)) terms
  have valEq (s) : (num u (binName s):ℝ) = w.c d (adjEdge (k₁ d) s) := by
    unfold w
    rw [sums,coefficient g f]
    exact Finset.sum_congr rfl (fun _ _ => binEq fb _)
  have fit (s) := store (p:=p) (h.cap (by decide)) (coefficientWidth g f d s) (valEq s)
  have fu := fb.trans (fr.more (by decide))
  have pos : ⌊val u.mem (r "outer")⌋₊ = ms.length := by
    rw [reg,fu.num _ (by decide),g.base.outer,Nat.floor_natCast]
  have axis : ⌊val u.mem (r "j")⌋₊ = d.val := by
    rw [reg,fr.num _ (by decide)];exact Nat.floor_natCast _
  let c := u.write ⟨"3/coef",ms.length,d.val,0⟩ (num u "minus")
  let y := c.write ⟨"3/coef",ms.length,d.val,1⟩ (num u "plus")
  have run : Front p storePair u y :=
    .cons (.put pos axis rfl rfl (fit false)) (.cons
      (.put pos axis (by change ⌊(1:ℚ)⌋₊=1;norm_num) rfl (fit true)) .nil)
  have same : Same a y pairedKeys :=
    writeCube (writeCube fu (by decide) _ _ _ _) (by decide) _ _ _ _
  refine ⟨y,(rn.append run).blockRun,same,?_,?_⟩
  · intro t lt s hs j k
    have ne := (by decide : ∀ s ∈ savedKeys, s ∉ binNames ∧ s ≠ "j") _ hs
    unfold y c
    rw [cubeAfter,if_neg (fun e => lt.ne e.2.1),cubeAfter,if_neg (fun e => lt.ne e.2.1),
      show cube u s t j k = cube b s t j k from fr.heap s ne.1 _ _ _]
    unfold b Point.set
    rw [cubeAfter,if_neg (fun e => ne.2 e.1),r₀.old t lt s hs]
  intro j lt s
  rcases Nat.lt_succ_iff_lt_or_eq.mp lt with e|e
  · unfold binSlot y c
    rw [cubeAfter,if_neg (fun t => e.ne t.2.2.1),cubeAfter,if_neg (fun t => e.ne t.2.2.1),
      show cube u "3/coef" ms.length j.val _ = cube b "3/coef" ms.length j.val _ from
        fr.heap "3/coef" (by decide) _ _ (if s then 1 else 0)]
    exact r₀.entries j e s
  have id : j=d := Fin.ext e
  subst j
  cases s
  · simpa [binSlot,y,c,cubeAfter,binName] using valEq false
  simpa [binSlot,y,c,cubeAfter,binName] using valEq true

end FixedPoint.Online.Proof.Rational
