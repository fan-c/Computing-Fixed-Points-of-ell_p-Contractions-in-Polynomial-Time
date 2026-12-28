import Machine.FnPayDot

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

def response (a : Point S) (l : Hyp (Fin D)) (j i : ℕ) := cube a "3/readout" (hypNum l) j i
def payCmd := block [set "dot" 0,dotLoop,
  put₃ "readout" (r "u") (r "j") (r "e") (r "dot"),set "norm" (hi (r "norm") (mag (r "dot")))]
def payNames := ["u","dot","f","3/readout","norm"]

structure Reads (X : Data (Fin D)) (B : Band (Tariff.Finite.capacity X)) (w : View b₀)
    (q : View.Key (scale X) → ℝ) (d : Fin D) (e : (scale X).Edge) (a : Point S)
    (i : ℕ) (v : Point S) : Prop where
  same : Same a v payNames
  width : Short (B.W 4) (num v "norm")
  outside : ∀ (l : Hyp (Fin D)) j k, j ≠ d.val ∨ k ≠ e.val → response v l j k = response a l j k
  seen : ∀ l, hypNum l < i → (response v l d.val e.val:ℝ) = line X w q d e l
  upper : ∀ l, hypNum l < i → |line X w q d e l| ≤ (num v "norm":ℝ)
  lower : (num v "norm":ℝ) ≤ Flip.norm (line X w q d e)

theorem magCast (u : Point S) (s : String) : (val u.mem (mag (r s)):ℝ) = |(num u s:ℝ)| := by
  change ((max (num u s) (0-num u s):ℚ):ℝ) = _
  rw [zero_sub,Rat.cast_max,Rat.cast_neg,← abs_eq_max_neg]

set_option maxHeartbeats 1800000 in
theorem payStep (h : Budget p X B) (size : Rates X B w₀ q) (g : DotInput p X w₀ q d e a)
    (l : Hyp (Fin D)) (c : Reads X B w₀ q d e a (hypNum l) v) :
    ∃ z, Runs p payCmd (v.set "u" (hypNum l)) z ∧ Reads X B w₀ q d e a (hypNum l+1) z := by
  let r₁ := v.set "u" (hypNum l)
  let r₂ := r₁.set "dot" 0
  have f : Same a r₂ payNames := (c.same.set (by decide) _).set (by decide) _
  obtain ⟨u,run,b,dot⟩ := (g.copy f (by decide)).sum (l:=l) rfl h size rfl
  have j := (g.copy (f.trans (b.more (by decide))) (by decide))
  let y := u.write ⟨"3/readout",hypNum l,d.val,e.val⟩ (num u "dot")
  let r₃ := max (num v "norm") (max (num u "dot") (-num u "dot"))
  let z := y.set "norm" r₃
  have h₁ : ⌊val u.mem (r "u")⌋₊ = hypNum l := by
    rw [reg,b.num _ (by decide)];exact Nat.floor_natCast _
  have h₂ : ⌊val u.mem (r "j")⌋₊ = d.val := by rw [reg,j.axis,Nat.floor_natCast]
  have h₃ : ⌊val u.mem (r "e")⌋₊ = e.val := by rw [reg,j.edge,Nat.floor_natCast]
  have k : val y.mem (hi (r "norm") (mag (r "dot"))) = r₃ := by
    change max (num u "norm") (max (num u "dot") (0-num u "dot")) = _
    rw [zero_sub,b.num "norm" (by decide)];rfl
  have cast : (r₃:ℝ) = max (num v "norm":ℝ) |line X w₀ q d e l| := by
    unfold r₃;rw [Rat.cast_max,Rat.cast_max,Rat.cast_neg,← abs_eq_max_neg,dot]
  have narrow : Short (B.W 4) (r₃:ℝ) := by
    rw [cast,max_def];split
    · exact absWidth (size.total _ _ _)
    · exact c.width
  have writes : Runs p payCmd r₁ z :=
    Runs.cons (.set rfl (fit_zero _)) (run.cons
      ((Runs.put (n:="3/readout") (e:=r "dot") h₁ h₂ h₃ rfl (store (q:=num u "dot") (h.cap (by decide)) (size.total d e l) dot)).cons
      ((Runs.set (n:="norm") k (store (h.cap (by decide)) narrow rfl)).cons Runs.skip)))
  have get (m : Hyp (Fin D)) (j k) : response z m j k =
      if hypNum m=hypNum l ∧ j=d.val ∧ k=e.val then num u "dot" else response v m j k := by
    change cube y "3/readout" _ _ _ = _
    unfold y;rw [cubeAfter]
    simp only [true_and]
    have pre : cube u "3/readout" (hypNum m) j k = response v m j k :=
      b.heap "3/readout" (by decide) _ _ _
    rw [pre]
  have forward := writeCube (f.trans (b.more (by decide))) (s:="3/readout") (by decide)
    (hypNum l) d.val e.val (num u "dot")
  refine ⟨z,writes,forward.set (by decide) _,narrow,?_,?_,?_,?_⟩
  · intro m j k diff
    rw [get,if_neg (fun x => diff.elim (· x.2.1) (· x.2.2)),c.outside _ _ _ diff]
  · intro m hm;rw [get]
    split
    · next eq => rw [hypInject eq.1,dot]
    · next ne => exact c.seen m (by simp at ne;omega)
  · intro m hm
    change _ ≤ (r₃:ℝ)
    rw [cast]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hm with lt|eq
    · exact (c.upper _ lt).trans (le_max_left _ _)
    rw [hypInject eq];exact le_max_right _ _
  change (r₃:ℝ) ≤ _
  rw [cast];exact max_le c.lower (Flip.component _ _)

end FixedPoint.Online.Proof.Rational
