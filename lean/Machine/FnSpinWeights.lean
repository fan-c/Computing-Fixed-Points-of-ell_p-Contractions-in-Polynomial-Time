import Machine.FnArmSum

noncomputable section
namespace FixedPoint.Online.Proof.Rational
open Bits Cells Selection RatGame
variable {S : Type} {p : Env S} {a v u : Point S} {m n i j k w : ℕ}
  {b : Tariff.Size} {D : Band b} {x y r₀ : ℝ}

open Design
variable {D : ℕ} [NeZero D] {X : Data (Fin D)} {B : Band (Tariff.Finite.capacity X)}
  {b₀ : FixedPoint.State (Fin D)} {w₀ : View b₀} {d : Fin D} {t : (Design.scale X).Mark}
  {l : Hyp (Fin D)}

open Games
variable {q : View.Key (scale X) → ℝ} {e : (scale X).Edge}

open Flip
variable {χ : Interior (scale X) → Bool}

def coefficients (v : Point S) (l : Hyp (Fin D)) := cell v "1/omega" (hypNum l) 0
def weightScratch := ["normW","u","1/omega","W","j","e"]
def weightBlock := block [set "W" (3*r "T"),armCmd,put "omega" (r "u") (r "W"),
  inc "normW" (r "W")]

structure Totals (X : Data (Fin D)) (w : View b₀) (q : View.Key (scale X) → ℝ)
    (χ : Interior (scale X) → Bool) (a : Point S) (i : ℕ) (v : Point S) : Prop where
  same : Same a v weightScratch
  copied : ∀ l, hypNum l < i → (coefficients v l:ℝ) = arm X w q χ l
  sum : (num v "normW":ℝ) = partialSum hypNum (arm X w q χ) i

structure Factors (X : Data (Fin D)) (w : View b₀) (q : View.Key (scale X) → ℝ)
    (χ : Interior (scale X) → Bool) (v : Point S) : Prop where
  copied : ∀ l, (coefficients v l:ℝ) = arm X w q χ l
  sum : (num v "normW":ℝ) = ∑ l,arm X w q χ l

theorem Factors.copy {names : List String} (g : Factors X w₀ q χ a)
    (f : Same a v names) (ok : "1/omega" ∉ names) (keep : "normW" ∉ names) :
    Factors X w₀ q χ v :=
  ⟨fun l => (congrArg Rat.cast (f.cell _ ok _ _)).trans (g.copied l),
    (congrArg Rat.cast (f.num _ keep)).trans g.sum⟩

set_option maxHeartbeats 1400000 in
theorem weightStep (h : Budget p X B) (size : Rates X B w₀ q)
    (f : Totals X w₀ q χ a (hypNum l) v)
    (g : ArmInput p X w₀ q χ l (v.set "u" (hypNum l))) :
    ∃ y, Runs p weightBlock (v.set "u" (hypNum l)) y ∧
      Totals X w₀ q χ a (hypNum l+1) y := by
  let z := v.set "u" (hypNum l)
  let b := z.set "W" (val z.mem (3*r "T"))
  have init : (val z.mem (3*r "T"):ℝ) = initialW X := by
    change (((3:ℚ)*num z "T":ℚ):ℝ) = _
    rw [g.const.turns,Rat.cast_mul,Rat.cast_natCast,initialW,turns_eq];norm_num
  have fr : Same z b armScratch := (Same.refl _).set (by decide) _
  obtain ⟨u,rn,keep,weight⟩ := (g.copy fr (by decide)).run h size init
  let c := u.write ⟨"1/omega",hypNum l,0,0⟩ (num u "W")
  let y := c.set "normW" (num u "normW"+num u "W")
  have pos : ⌊val u.mem (r "u")⌋₊ = hypNum l := by
    rw [reg,keep.num _ (by decide)];exact Nat.floor_natCast _
  have sum : ((num u "normW"+num u "W":ℚ):ℝ) =
      partialSum hypNum (arm X w₀ q χ) (hypNum l+1) := by
    rw [Rat.cast_add,weight,keep.num "normW" (by decide),
      partialNext (ord:=hypNum) (fun _ _ eq => hypInject eq)]
    exact congrArg (·+_) f.sum
  have width := partialSize (l:=6) (f:=arm X w₀ q χ) B (Tariff.Finite.fits X).hyp
    (fun i => (size.W χ i).up (by omega)) hypNum (hypNum l+1)
  have run : Runs p weightBlock z y :=
    (setReal (s:="W") (startShort B) (h.cap (by decide)) init).cons (rn.cons
    ((Runs.put (n:="1/omega") (e:=r "W") (j:=0) (k:=0) pos rfl rfl rfl
      (store (q:=num u "W") (h.cap (by decide)) (size.W χ l) weight)).cons
    ((show Runs p (inc "normW" (r "W")) c y from
      .set rfl (store (q:=num u "normW"+num u "W") (h.cap (by decide)) width sum)).cons Runs.skip)))
  have frame : Same a u weightScratch :=
    (f.same.set (s:="u") (by decide) _).trans ((fr.trans keep).more (by decide))
  refine ⟨y,run,(frame.write (by decide) _ _ _).set (by decide) _,?_,sum⟩
  intro m lt
  change (cell c "1/omega" (hypNum m) 0:ℝ) = _
  unfold c;rw [afterWrite]
  rcases Nat.lt_succ_iff_lt_or_eq.mp lt with e|e
  · rw [if_neg (by simp [e.ne]),keep.cell _ (by decide)]
    exact f.copied _ e
  rw [hypInject e,if_pos (by simp),weight]

end FixedPoint.Online.Proof.Rational
