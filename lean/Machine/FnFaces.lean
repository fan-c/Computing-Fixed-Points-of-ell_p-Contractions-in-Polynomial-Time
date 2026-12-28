import Machine.FnBoxWidth

noncomputable section
namespace FixedPoint.Online.Proof.Rational
open Bits Cells Selection RatGame
variable {S : Type} {p : Env S} {a v u : Point S} {m n i j k w : ℕ}
  {b : Tariff.Size} {D : Band b} {x y r₀ : ℝ}

open Design
variable {D : ℕ} [NeZero D] {X : Data (Fin D)} {B : Band (Tariff.Finite.capacity X)}
  {b₀ : FixedPoint.State (Fin D)} {w₀ : View b₀} {d : Fin D} {t : (Design.scale X).Mark}
  {l : Hyp (Fin D)}

def hypNum {D : ℕ} (l : Hyp (Fin D)) := 2*l.1.val+(if l.2 then 1 else 0)

omit [NeZero D] in
theorem hypDiv (l : Hyp (Fin D)) : hypNum l / 2 = l.1.val := by
  unfold hypNum;split <;> omega

omit [NeZero D] in
theorem hypBound (l : Hyp (Fin D)) : hypNum l < Fintype.card (Hyp (Fin D)) := by
  rw [hypotheses,Fintype.card_fin];unfold hypNum;split <;> omega

omit [NeZero D] in
theorem hypAt {i : ℕ} (h : i < Fintype.card (Hyp (Fin D))) :
    ∃ l : Hyp (Fin D), hypNum l = i := by
  rw [hypotheses,Fintype.card_fin] at h
  refine ⟨(⟨i/2,by omega⟩,decide (i%2=1)),?_⟩
  simp [hypNum];split <;> omega

omit [NeZero D] in
theorem hypInject {l g : Hyp (Fin D)} (e : hypNum l = hypNum g) : l = g := by
  have v := hypDiv l
  rw [e,hypDiv] at v
  rcases l with ⟨x,_|_⟩ <;> rcases g with ⟨y,_|_⟩ <;>
    simp [hypNum] at e v ⊢ <;> first | exact Fin.ext v.symm | omega

def axisTest := eq (Finite.axis (r "u")) (r "j")
def posTest := Finite.sign (r "u")
def leftTest := lt (Finite.upper (r "j") (r "c")) (Finite.med (r "j"))
def rightTest := lt (Finite.med (r "j")) (Finite.mark (r "j") (r "c"))
def posFix := onlyIf leftTest (set "lower" (Finite.cap (r "j") (r "c")))
def negFix := onlyIf rightTest (set "higher" (-Finite.cap (r "j") (r "c")))
def switchFace := onlyIf axisTest (.cond posTest posFix negFix)
def faceCmd := [set "lower" (-2),set "higher" 2,switchFace]
def twoNames := ["lower","higher"]

def loFace (s : Scale (X.p-1) X.z) (w : View b₀) (l : Hyp (Fin D)) (d : Fin D) (t : s.Mark) :=
  if d=l.1 ∧ l.2=true ∧ (w.piece s d t).b < w.m d then w.scale s d t else -2
def hiFace (s : Scale (X.p-1) X.z) (w : View b₀) (l : Hyp (Fin D)) (d : Fin D) (t : s.Mark) :=
  if d=l.1 ∧ l.2=false ∧ w.m d < (w.piece s d t).a then -w.scale s d t else 2

structure AtFace (X : Data (Fin D)) (w : View b₀) (l : Hyp (Fin D)) (d : Fin D)
    (t : (Design.scale X).Mark) (a : Point S) : Prop where
  hyp : num a "u" = hypNum l
  axis : num a "j" = d.val
  pos : num a "c" = (Design.scale X).markNumber t
  data : Table X (w.valid d) d.val a

variable (f : AtFace X w₀ l d t a)
include f

theorem AtFace.matchAxis : val a.mem axisTest = 1 ↔ d=l.1 := by
  change (if (⌊num a "u"/2⌋₊:ℚ) = num a "j" then (1:ℚ) else 0) = 1 ↔ _
  have h : ⌊(hypNum l:ℚ)/2⌋₊ = l.1.val := by
    rw [Nat.floor_eq_iff (by positivity),le_div_iff₀ (by norm_num),div_lt_iff₀ (by norm_num)]
    have z : hypNum l / 2 = l.1.val := hypDiv _
    exact ⟨by exact_mod_cast (by omega : l.1.val*2 ≤ hypNum l),
      by exact_mod_cast (by omega : hypNum l < (l.1.val+1)*2)⟩
  rw [f.hyp,h,f.axis];simp [Fin.ext_iff,eq_comm]

theorem AtFace.sign : val a.mem posTest = 1 ↔ l.2 = true := by
  change num a "u"-2*(⌊num a "u"/2⌋₊:ℚ)=1 ↔ _
  have h : ⌊(hypNum l:ℚ)/2⌋₊ = l.1.val := by
    rw [Nat.floor_eq_iff (by positivity),le_div_iff₀ (by norm_num),div_lt_iff₀ (by norm_num)]
    have z : hypNum l / 2 = l.1.val := hypDiv _
    exact ⟨by exact_mod_cast (by omega : l.1.val*2 ≤ hypNum l),
      by exact_mod_cast (by omega : hypNum l < (l.1.val+1)*2)⟩
  rw [f.hyp,h]
  rcases l with ⟨j,_|_⟩ <;> simp [hypNum]

theorem AtFace.left : val a.mem leftTest = 1 ↔ (w₀.piece (scale X) d t).b < w₀.m d := by
  change (if cell a "2/upper" ⌊num a "j"⌋₊ ⌊num a "c"⌋₊ < cell a "1/med" ⌊num a "j"⌋₊ 0
    then (1:ℚ) else 0) = 1 ↔ (scale X).next (w₀.valid d) t < Scale.median (w₀.valid d)
  rw [f.axis,f.pos,Nat.floor_natCast,Nat.floor_natCast,← f.data.med,← (f.data.values t).upper,
    Rat.cast_lt];simp

theorem AtFace.right : val a.mem rightTest = 1 ↔ w₀.m d < (w₀.piece (scale X) d t).a := by
  change (if cell a "1/med" ⌊num a "j"⌋₊ 0 < cell a "2/mark" ⌊num a "j"⌋₊ ⌊num a "c"⌋₊
    then (1:ℚ) else 0) = 1 ↔ Scale.median (w₀.valid d) < (scale X).mark (w₀.valid d) t
  rw [f.axis,f.pos,Nat.floor_natCast,Nat.floor_natCast,← f.data.med,← f.data.mark t,Rat.cast_lt];simp

theorem AtFace.cap : (val a.mem (Finite.cap (r "j") (r "c")):ℝ) = w₀.scale (scale X) d t := by
  change (cell a "2/cap" ⌊num a "j"⌋₊ ⌊num a "c"⌋₊:ℝ) = _
  rw [f.axis,f.pos,Nat.floor_natCast,Nat.floor_natCast];exact (f.data.values t).cap

end FixedPoint.Online.Proof.Rational
