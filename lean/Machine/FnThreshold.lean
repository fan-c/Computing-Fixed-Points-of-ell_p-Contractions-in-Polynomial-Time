import Machine.FnScoreStep

noncomputable section
namespace FixedPoint.Online.Proof.Rational
open Bits Cells Selection RatGame
variable {S : Type} {p : Env S} {a v u : Point S} {m n i j k w : ℕ}
  {b : Tariff.Size} {D : Band b} {x y r₀ : ℝ}

open Design
variable {J : Type} [Fintype J] [Nonempty J] {X : Data J} {B : Band (Tariff.Finite.capacity X)}

def threshNames := "threshold" :: powerKeys
def epsPower := r "eps"/2
def finalTest := [Finite.power epsPower,set "threshold" (epsPower*r "pw"),
  onlyIf (lt 0 (r "frac")) (set "threshold" (3*r "threshold"/4))]

theorem fractionalTest (g : Constants p X a) :
    val a.mem (lt 0 (r "frac")) = 1 ↔ X.p-1 ≠ (⌊X.p-1⌋₊:ℝ) := by
  change (if 0 < num a "frac" then (1:ℚ) else 0) = 1 ↔ _
  have e : 0 < num a "frac" ↔ X.p-1 ≠ (⌊X.p-1⌋₊:ℝ) := by
    rw [← Rat.cast_lt (K:=ℝ),Rat.cast_zero,g.frac,sub_pos]
    exact ⟨fun l => l.ne',fun ne => lt_of_le_of_ne (Nat.floor_le (sub_nonneg.mpr X.hp.le)) (Ne.symm ne)⟩
  simp [e]

theorem halfEps (g : Constants p X a) :
    (val a.mem epsPower:ℝ) = X.ε/2 := by
  change ((num a "eps"/2:ℚ):ℝ) = _
  rw [Rat.cast_div,g.eps];norm_num

set_option maxHeartbeats 800000 in
theorem thresholdRun (h : Budget p X B) (g : Constants p X a) :
    ∃ v, Front p finalTest a v ∧ Same a v threshNames ∧
      (num v "threshold":ℝ) =
      (if X.p-1 = (⌊X.p-1⌋₊:ℝ) then (1:ℝ) else 3/4) * X.score (X.ε/2) := by
  have half : Short (B.W 2) (X.ε/2) :=
    (shortDiv h.eps (by simpa using shortLit (l:=0) (n:=2) B (by decide))).up (B.mono (by decide))
  have base : Short (B.W 9) (X.score (X.ε/2)) :=
    shortMul (half.up (B.mono (by decide))) (pwWidth h half (by decide))
  obtain ⟨u,go,fr,pw⟩ := runPower h g (halfEps g) half (by decide) (by decide)
  have first : (val u.mem (epsPower*r "pw"):ℝ) = X.score (X.ε/2) := by
    change ((val u.mem epsPower*num u "pw":ℚ):ℝ) = _
    rw [Rat.cast_mul,halfEps (g.frame fr (by decide) (by decide)),pw];rfl
  let v := u.set "threshold" (val u.mem (epsPower*r "pw"))
  have fn : Same a v threshNames := (fr.more (ys:=threshNames) (by decide)).set (by decide) _
  have r₁ := setReal (s:="threshold") base (h.cap (by decide)) first
  have flag := fractionalTest (g.frame fn (by decide) (by decide))
  by_cases e : X.p-1 = (⌊X.p-1⌋₊:ℝ)
  · exact ⟨v,.cons go (.cons r₁ (.cons (Walk.ifNo (flag.not.mpr (not_not.mpr e))) .nil)),fn,
      by rw [if_pos e,one_mul];exact first⟩
  have adj : Short (B.W 11) (3*X.score (X.ε/2)/4) :=
    shortDiv (shortMul (by simpa using shortLit (l:=9) (n:=3) B (by decide)) base)
      (by simpa using shortLit (l:=10) (n:=4) B (by decide))
  have corr : (val v.mem (3*r "threshold"/4):ℝ) = 3*X.score (X.ε/2)/4 := by
    change ((3*val u.mem (epsPower*r "pw")/4:ℚ):ℝ) = _
    rw [Rat.cast_div,Rat.cast_mul,first];norm_num
  exact ⟨_,.cons go (.cons r₁ (.cons (Walk.ifYes (flag.mpr e)
    (setReal (s:="threshold") adj (h.cap (by decide)) corr)) .nil)),
    fn.set (by decide) _,by rw [if_neg e,div_mul_eq_mul_div];exact corr⟩

end FixedPoint.Online.Proof.Rational
