import Machine.FnSeeker

noncomputable section
namespace FixedPoint.Online.Proof.Rational
open Bits Cells Selection RatGame
variable {S : Type} {p : Env S} {a v u : Point S} {m n i j k w : ℕ}
  {b : Tariff.Size} {D : Band b} {x y r₀ : ℝ}

open Design
variable {D : ℕ} [NeZero D] {X : Data (Fin D)} {B : Band (Tariff.Finite.capacity X)}
  {b₀ : FixedPoint.State (Fin D)} {w₀ : View b₀} {d : Fin D} {t : (Design.scale X).Mark}
  {l : Hyp (Fin D)}

open Draft Games
variable {C : Span} {u₁ : (shape X).Key → ℝ}

def ratioExpr := r "leftValue"/(r "leftValue"-r "dot")

theorem bracketIndex (s : Shape x y) (f : ℕ → ℝ) (low : 0 < f 0) (high : f s.N ≤ 0) :
    (s.bracket f low high).val.i = target f s.bits 0 := by
  unfold target;rw [Nat.zero_add];rfl

theorem bracketFraction (s : Shape x y) (f : ℕ → ℝ) (low : 0 < f 0) (high : f s.N ≤ 0) :
    let i := (s.bracket f low high).val.i
    (s.bracket f low high).val.t = f i/(f i-f (i+1)) := by rfl

set_option maxHeartbeats 1900000 in
theorem bracketRun (g : Probe p X B C d u₁ a) (avail : Available p (scale X) (B.W 1))
    (low : 0 < readVertex X C u₁ 0) (high : readVertex X C u₁ (shape X).N ≤ 0)
    (short : Short (B.W 8) ((shape X).bracket (readVertex X C u₁) low high).val.t) :
    ∃ v, Runs p Finite.bracket a v ∧
      Mixed X C ((shape X).bracket (readVertex X C u₁) low high).val a v := by
  let f := readVertex X C u₁
  let t := ((shape X).bracket f low high).val
  obtain ⟨b,rn,fr,ix⟩ := seekRun g
  have i : num b "first" = t.i := ix.trans (congrArg Nat.cast (bracketIndex _ _ low high).symm)
  obtain ⟨u,first,s,dot⟩ := valueAt (idx:=r "first") (g.copy fr (by decide)) i
  let m := u.set "leftValue" (num u "dot")
  have step : Same a m interpolateNames :=
    ((fr.more (by decide)).trans (s.more (by decide))).set (by decide) _
  have left : Runs p (set "leftValue" (r "dot")) u m :=
    .set rfl (store (g.budget.cap (by decide)) (g.widths.dot _) dot)
  have read : val m.mem (r "first"+1) = ↑(t.i+1:ℕ) := by
    change num u "first"+1 = _
    rw [s.num _ (by decide),i,Nat.cast_succ]
  obtain ⟨v,last,c,value⟩ := valueAt (g.copy step (by decide)) read
  have frame := step.trans (c.more (by decide))
  have start : val v.mem (r "first") = t.i :=
    (c.num "first" (by decide)).trans ((s.num "first" (by decide)).trans i)
  have eq : (val (v.set "site" t.i).mem ratioExpr:ℝ) = t.t := by
    change ((num v "leftValue"/(num v "leftValue"-num v "dot"):ℚ):ℝ) = _
    rw [c.num "leftValue" (by decide),show num m "leftValue" = num u "dot" from rfl,
      Rat.cast_div,Rat.cast_sub,dot,value]
    exact (bracketFraction _ f low high).symm
  obtain ⟨y,go,z⟩ := mixedAt (g.copy frame (by decide)) avail t start eq short
  have program : Front p startSeek a b := rn
  exact ⟨y,(program.append (.cons first (.cons left (.cons last (.cons go .nil))))).blockRun,
    z.before frame (by decide)⟩

end FixedPoint.Online.Proof.Rational
