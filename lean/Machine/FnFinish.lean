import Machine.FnScale

noncomputable section
namespace FixedPoint.Online.Proof.Rational
open Bits Cells Selection RatGame
variable {S : Type} {p : Env S} {a v u : Point S} {m n i j k w : ℕ}
  {b : Tariff.Size} {D : Band b} {x y r₀ : ℝ}

def isLast := eq (r "taken") (r "M")
def lastCmd := set "pw" (r "pw"*r "unit")
def polyCmd := block [Finite.series (1-r "unit"),set "pw" (r "pw"*r "series")]
def finish := C.cond isLast lastCmd polyCmd

theorem finishPower {l : ℕ} (src : Prepared a r₀ m) (fw : Short (D.W l) r₀)
    (xw : Short (D.W l) x) (len : m+7 ≤ b.H) (cnt : n ≤ b.H)
    (room : D.W (l+6) ≤ p.W) (rem : i+k=m) (st : Step a v r₀ x m n i k)
    (stop : k=0 ∨ 1/2 ≤ (num v "unit":ℝ)) (fuel : b.H ≤ p.K) :
    ∃ y, Runs p finish v y ∧ Same a y powerKeys ∧
      (num y "pw":ℝ) = x^n * fraction r₀ m m x := by
  have eqn : val v.mem isLast = 1 ↔ i = m := by
    change (if num v "taken" = num v "M" then (1:ℚ) else 0) = 1 ↔ _
    rw [st.taken,st.same.num _ (by decide),src.degree];simp
  have small : Short (D.W (l+5)) (num v "pw") := by
    rw [st.value];exact (smallPw fw xw len cnt (by omega)).up (D.mono (by omega))
  have unit : Short (D.W (l+2)) (num v "unit") := by
    rw [st.unit];exact smallUnit xw (by omega)
  cases k with
  | zero =>
    have last := eqn.mpr (by omega)
    let q := num v "pw"*num v "unit"
    have A : bitsOK p.W q := by
      apply fits _ room
      unfold q;rw [Rat.cast_mul];exact shortMul small (unit.up (D.mono (by omega)))
    have h : Runs p lastCmd v (v.set "pw" q) := .set rfl A
    have g : Runs p finish v (v.set "pw" q) :=
      fun _ => .internal (by simp [Point.cursor,step,dispatch,finish,last]) rfl rfl (h _)
    refine ⟨_,g,st.same.set (by decide) _,?_⟩
    change (q:ℝ) = _
    unfold q;rw [Rat.cast_mul,← st.correct,fraction]
  | succ k =>
    have early := eqn.not.mpr (by omega)
    have h : 1/2 ≤ (num v "unit":ℝ) := stop.resolve_left (by omega)
    have arg : (val v.mem (1-r "unit"):ℝ) = 1-(num v "unit":ℝ) := by
      change ((1-num v "unit":ℚ):ℝ) = _;push_cast;rfl
    have z : Short (D.W (l+3)) (1-(num v "unit":ℝ)) :=
      (Bits.one.sub unit).up (le_trans (by omega) (enlarge D (l+2)))
    have degree := (st.same.num "M" (by decide)).trans src.degree
    have frac := (congrArg Rat.cast (st.same.num "frac" (by decide))).trans src.frac
    obtain ⟨u,run,fr,total⟩ := seriesRun degree frac arg
      (fw.up (D.mono (by omega : l ≤ l+3))) z len fuel ((D.mono (by omega)).trans room)
    let q := num u "pw"*num u "series"
    have e : (q:ℝ) = (num v "pw":ℝ)*Taylor.P r₀ (-1) (m+6) (1-num v "unit") := by
      unfold q;rw [Rat.cast_mul,fr.num "pw" (by decide),total]
    have A : bitsOK p.W q := by
      apply fits _ room
      rw [e];exact shortMul small (shortSeries (fw.up (D.mono (by omega))) z len)
    have r : Runs p polyCmd v (u.set "pw" q) := run.cons (.cons (.set rfl A) .skip)
    have g : Runs p finish v (u.set "pw" q) :=
      fun _ => .internal (by simp [Point.cursor,step,dispatch,finish,early]) rfl rfl (r _)
    refine ⟨_,g,(st.same.trans (fr.more (by decide))).set (by decide) _,?_⟩
    change (q:ℝ) = _
    rw [e,← st.correct,fraction,if_pos h]

end FixedPoint.Online.Proof.Rational
