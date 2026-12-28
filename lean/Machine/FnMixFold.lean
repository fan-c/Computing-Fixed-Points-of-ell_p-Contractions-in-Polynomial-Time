import Machine.FnCoefficient

noncomputable section
namespace FixedPoint.Online.Proof.Rational
open Bits Cells Selection RatGame
variable {S : Type} {p : Env S} {a v u : Point S} {m n i j k w : ℕ}
  {b : Tariff.Size} {D : Band b} {x y r₀ : ℝ}


def binName (s : Bool) := if s then "plus" else "minus"
def binArg (s : Bool) := ans (1+r "a") *
  (if s then hi 0 (at₂ "face" (r "a") (r "j")) else lo 0 (at₂ "face" (r "a") (r "j")))
def binStep (s : Bool) := inc (binName s) (binArg s)
def binCmd := block [binStep false,binStep true]
def binLoop := times "a" (r "numInner") binCmd
def binNames := ["a","plus","minus"]
def binTotals (a : Point S) (j n : ℕ) (s : Bool) (i : ℕ) :=
  partialSum Fin.val (fun k : Fin n => mixTerm a j s k.val) i

theorem binRead (s : Bool) (f : Same a v binNames) (ax : num v "j" = j) (idx : num v "a" = i) :
    (val v.mem (binArg s):ℝ) = mixTerm a j s i := by
  have h : ⌊(1:ℚ)+num v "a"⌋₊ = 1+i := by rw [idx,add_comm,← Nat.cast_succ,Nat.floor_natCast,add_comm]
  cases s
  · change ((Check.part v.mem.reply ⌊(1:ℚ)+num v "a"⌋₊ *
      min 0 (cell v "2/face" ⌊num v "a"⌋₊ ⌊num v "j"⌋₊):ℚ):ℝ) = _
    rw [h,idx,ax,Nat.floor_natCast,Nat.floor_natCast,f.cell _ (by decide),f.reply,
      Rat.cast_mul,Rat.cast_min,Rat.cast_zero,min_comm];rfl
  change ((Check.part v.mem.reply ⌊(1:ℚ)+num v "a"⌋₊ *
    max 0 (cell v "2/face" ⌊num v "a"⌋₊ ⌊num v "j"⌋₊):ℚ):ℝ) = _
  rw [h,idx,ax,Nat.floor_natCast,Nat.floor_natCast,f.cell _ (by decide),f.reply,
    Rat.cast_mul,Rat.cast_max,Rat.cast_zero,max_comm];rfl

def Bins (a : Point S) (j n i : ℕ) (v : Point S) :=
  Same a v binNames ∧ ∀ s, (num v (binName s):ℝ) = binTotals a j n s i

set_option maxHeartbeats 1200000 in
theorem binRun (D : Band b) (ax : num a "j" = j) (len : num a "numInner" = n)
    (size : n ≤ b.H) (fuel : n ≤ p.K) (room : D.W 12 ≤ p.W)
    (terms : ∀ s, ∀ i : Fin n, Short (64*D.W 11) (mixTerm a j s i.val)) :
    ∃ v, Front p [set "minus" 0,set "plus" 0,binLoop] a v ∧ Same a v binNames ∧
      ∀ s, (num v (binName s):ℝ) = ∑ i : Fin n, mixTerm a j s i.val := by
  let z := (a.set "minus" 0).set "plus" 0
  have init : Bins a j n 0 z := by
    refine ⟨((Same.refl _).set (by decide) _).set (by decide) _,?_⟩
    intro s;rw [binTotals,partialFirst];cases s <;> exact Rat.cast_zero
  have count : ⌊val z.mem (r "numInner")⌋₊ = n := by
    rw [reg,init.1.num _ (by decide),len,Nat.floor_natCast]
  have step (i) (lt : i < n) (u) (g : Bins a j n i u) :
      ∃ v, Runs p binCmd (u.set "a" i) v ∧ Bins a j n (i+1) v := by
    let k : Fin n := ⟨i,lt⟩
    have one (s : Bool) (v : Point S) (f : Same a v binNames) (t : num v "a" = i)
        (equ : (num v (binName s):ℝ) = binTotals a j n s i) :
        Runs p (binStep s) v (v.set (binName s) (val v.mem (r (binName s)+binArg s))) ∧
          (val v.mem (r (binName s)+binArg s):ℝ) = binTotals a j n s (i+1) := by
      have eq : (val v.mem (r (binName s)+binArg s):ℝ) = binTotals a j n s (i+1) := by
        change ((num v (binName s)+val v.mem (binArg s):ℚ):ℝ) = _
        rw [Rat.cast_add,binRead s f ((f.num _ (by decide)).trans ax) t,equ]
        exact (partialNext (ord:=Fin.val) (fun _ _ h => Fin.ext h)
          (fun q : Fin n => mixTerm a j s q.val) k).symm
      exact ⟨setReal (partialSize (l:=11) D (by rw [Fintype.card_fin];exact size)
        (terms s) _ _) room eq,eq⟩
    let w := u.set "a" i
    have fw : Same a w binNames := g.1.set (by decide) _
    obtain ⟨left,el⟩ := one false w fw rfl (g.2 false)
    obtain ⟨right,er⟩ := one true _ (fw.set (s:="minus") (by decide)
      (val w.mem (r "minus"+binArg false))) rfl (g.2 true)
    refine ⟨_,left.cons (right.cons .skip),(fw.set (by decide) _).set (by decide) _,?_⟩
    intro s;cases s
    · exact el
    exact er
  obtain ⟨v,rn,f⟩ := iterate (s:="a") count fuel init step
  refine ⟨v,.cons (.set rfl (fit_zero _)) (.cons (.set rfl (fit_zero _)) (.cons rn .nil)),f.1,?_⟩
  intro s;rw [f.2 s,binTotals,partialLast (fun i => i.isLt)]

end FixedPoint.Online.Proof.Rational
