import Machine.FnMeasure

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

def faceRead (s : Bool) := if s then Finite.intervalR (r "j") else Finite.intervalL (r "j")
def faceTerm (s : Bool) := if s then hi 0 (r "g") else lo 0 (r "g")
def gate (s : Bool) := onlyIf (eq readPoint (faceRead s)) (set "perp" (faceTerm s))
def clampZero (s : Bool) (x : ℝ) := if s then max x 0 else min x 0

theorem clampShort (s : Bool) (h : Short w x) : Short w (clampZero s x) := by
  have z := Bits.zero.up (Nat.zero_le w)
  cases s <;> simp only [clampZero,Bool.false_eq_true,if_false,if_true,min_def,max_def] <;>
    split <;> assumption

omit [NeZero p.x.d] in
theorem onFace (s : Bool) {g : ℝ} {l : ℕ} (h : Short (D.W l) g) (hw : D.W l ≤ p.W)
    (r₁ : (num a "g":ℝ) = g)
    (pt : (val a.mem readPoint:ℝ) = x) (ed : (val a.mem (faceRead s):ℝ) = y) :
    ∃ v, Runs p (gate s) a v ∧ Same a v ["perp"] ∧
      (num v "perp":ℝ) = if x=y then clampZero s g else (num a "perp":ℝ) := by
  have iff : val a.mem (eq readPoint (faceRead s)) = 1 ↔ x=y := by
    rw [testEq,← Rat.cast_inj (α:=ℝ),pt,ed]
  by_cases e : x=y
  · have read : (val a.mem (faceTerm s):ℝ) = clampZero s g := by
      cases s
      · change ((min 0 (num a "g"):ℚ):ℝ) = min g 0
        rw [Rat.cast_min,Rat.cast_zero,r₁,min_comm]
      · change ((max 0 (num a "g"):ℚ):ℝ) = max g 0
        rw [Rat.cast_max,Rat.cast_zero,r₁,max_comm]
    exact ⟨_,Walk.ifYes (iff.mpr e) (setReal (s:="perp") (clampShort s h) hw read),
      (Same.refl a).set (by decide) _,by rw [if_pos e];exact read⟩
  exact ⟨a,Walk.ifNo (iff.not.mpr e),Same.refl a,by rw [if_neg e]⟩

theorem twoFaces {l r x g : ℝ} (u : l < r) :
    (if x=r then clampZero true g else if x=l then clampZero false g else 0) =
      leftPart l x g + rightPart r x g := by
  by_cases e : x=r
  · simp [e,leftPart,rightPart,clampZero,u.ne']
  simp [leftPart,rightPart,e,clampZero]

theorem normalWidth {l r x g : ℝ} (u : l < r) (h : Short w g) :
    Short w (leftPart l x g + rightPart r x g) := by
  rw [← twoFaces u]
  split
  · exact clampShort _ h
  split
  · exact clampShort _ h
  exact Bits.zero.up (Nat.zero_le _)

theorem separated {l r x g : ℝ} (u : l < r) (s : Bool) :
    clampZero s (leftPart l x g + rightPart r x g) =
      if s then rightPart r x g else leftPart l x g := by
  by_cases e : x=r
  · cases s <;> simp [e,leftPart,rightPart,clampZero,u.ne']
  by_cases t : x=l
  · cases s <;> simp [t,leftPart,rightPart,clampZero,u.ne]
  cases s <;> simp [e,t,leftPart,rightPart,clampZero]

end FixedPoint.Online.Proof.Rational
