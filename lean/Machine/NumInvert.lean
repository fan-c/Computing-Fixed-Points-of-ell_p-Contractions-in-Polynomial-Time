import Machine.NumSlices

/-! The signed rank and the ordinary (zero bias) inverse use the same
bounded loop. Every machine write below carries its own width check. -/
noncomputable section
namespace FixedPoint.Online.Proof.Slices
open Bits Cells Selection
variable {S : Type} {p : Env S} {a v : Point S} {i j m w : ℕ}
  {c : Curve m} {b x : ℝ}

def scratch := ["ja","bias","need","inv","found","piece","height","start","weight"]
def setup (axis prob extra : E) : List C := [
  set "ja" axis,set "bias" extra,set "need" (prob*(total (r "ja")+(r "bias"))),
  set "inv" 0,set "found" 0]
def readPiece : List C := [
  set "height" (ht (r "ja") (r "piece")+(r "bias")),
  set "start" (edge (r "ja") (r "piece")),
  set "weight" ((r "height")*(edge (r "ja") ((r "piece")+1)-(r "start")))]
def success := block [set "inv" ((r "start")+(r "need")/(r "height")),set "found" 1]
def advance := set "need" ((r "need")-(r "weight"))
def choosePiece := C.cond (le (r "need") (r "weight")) success advance
def visit := block (readPiece ++ [choosePiece])
def keep := eq (r "found") 0
def count := Online.m (r "ja")

def room (m w : ℕ) := m*(3*w+2)+10*w+8

structure Reads (a : Point S) (j : ℕ) (c : Curve m) : Prop where
  len : cell a "1/m" j 0 = m
  edge : ∀ i, i ≤ m → (cell a "2/edge" j i : ℝ) = c.e i
  ht : ∀ i, i < m → (cell a "2/u" j i : ℝ) = c.u i

structure Ready (p : Env S) (a : Point S) (j w : ℕ) (c : Curve m) (b x : ℝ) : Prop where
  data : Reads a j c
  width : Width c w
  bias : Short w b
  nonneg : 0 ≤ b
  target : Short w (c.cdf b x)
  output : Short w x
  inside : x ∈ Set.Icc (0:ℝ) 1
  capacity : room m w ≤ p.W

structure Waiting (a : Point S) (j : ℕ) (c : Curve m) (b x : ℝ) (i : ℕ) (v : Point S) : Prop where
  same : Same a v scratch
  axis : num v "ja" = j
  bias : (num v "bias":ℝ) = b
  need : (num v "need":ℝ) = c.cdf b x - c.cdf b (c.e i)
  flag : num v "found" = 0
  left : c.e i ≤ x

structure Loaded (a : Point S) (j : ℕ) (c : Curve m) (b x : ℝ) (i : ℕ) (v : Point S) : Prop
    extends Waiting a j c b x i v where
  height : (num v "height":ℝ) = c.u i + b
  point : (num v "start":ℝ) = c.e i
  weight : (num v "weight":ℝ) = (c.u i+b)*(c.e (i+1)-c.e i)

theorem read (h : Ready p a j w c b x) (f : Waiting a j c b x i v) (hi : i < m) :
    ∃ y, Front p readPiece (v.set "piece" i) y ∧ Loaded a j c b x i y := by
  let z := v.set "piece" i
  let u := cell v "2/u" j i + num v "bias"
  let l := cell v "2/edge" j i
  let rgt := cell v "2/edge" j (i+1)
  let q := u*(rgt-l)
  let y := (z.set "height" u).set "start" l
  have cap := h.capacity
  unfold room at cap
  have hu : (u:ℝ) = c.u i + b := by
    unfold u
    rw [Rat.cast_add,f.bias,f.same.cell _ (by decide),h.data.ht _ hi]
  have hl : (l:ℝ) = c.e i := by
    unfold l
    rw [f.same.cell _ (by decide),h.data.edge _ hi.le]
  have hr : (rgt:ℝ) = c.e (i+1) := by
    unfold rgt
    rw [f.same.cell _ (by decide),h.data.edge _ hi]
  have hq : (q:ℝ) = (c.u i+b)*(c.e (i+1)-c.e i) := by
    unfold q; rw [Rat.cast_mul,Rat.cast_sub,hu,hl,hr]
  have A : bitsOK p.W u := by
    apply fits (n:=w+w+1) _ (by omega)
    rw [hu];exact (h.width.heights _ hi).add h.bias
  have B : bitsOK p.W l := by
    apply fits (n:=w) _ (by omega)
    rw [hl];exact h.width.edges _ hi.le
  have C : bitsOK p.W q := by
    apply fits (n:=w+w+1+(w+w+1)) _ (by omega)
    rw [hq]
    exact ((h.width.heights _ hi).add h.bias).mul
      ((h.width.edges _ hi).sub (h.width.edges _ hi.le))
  refine ⟨y.set "weight" q,.cons (.set ?_ A) (.cons (.set ?_ B) (.cons (.set ?_ C) .nil)),
    ⟨⟨?_,?_,?_,?_,?_,f.left⟩,?_,?_,?_⟩⟩
  · change cell v "2/u" ⌊num v "ja"⌋₊ ⌊(i:ℚ)⌋₊ + num v "bias" = _
    rw [f.axis,Nat.floor_natCast,Nat.floor_natCast]
  · change cell v "2/edge" ⌊num v "ja"⌋₊ ⌊(i:ℚ)⌋₊ = _
    rw [f.axis,Nat.floor_natCast,Nat.floor_natCast]
  · change u*(cell v "2/edge" ⌊num v "ja"⌋₊ ⌊(i:ℚ)+1⌋₊-l) = _
    rw [f.axis,Nat.floor_natCast,← Nat.cast_succ,Nat.floor_natCast]
  · exact ((((f.same.set (s:="piece") (by decide) _).set (s:="height") (by decide) _).set
      (s:="start") (by decide) _).set (by decide) _)
  · exact f.axis
  · exact f.bias
  · exact f.need
  · exact f.flag
  · exact hu
  · exact hl
  · exact hq

theorem decision (h : Ready p a j w c b x) (f : Loaded a j c b x i v) (hi : i < m) :
    val v.mem (le (r "need") (r "weight")) = 1 ↔ x ≤ c.e (i+1) := by
  change (if num v "need" ≤ num v "weight" then (1:ℚ) else 0) = 1 ↔ _
  have test := c.test h.nonneg hi f.left h.inside.2
  rw [← f.need,← f.weight,Rat.cast_le] at test
  simp [test]

theorem miss (h : Ready p a j w c b x) (f : Loaded a j c b x i v) (hi : i < m)
    (lt : c.e (i+1) < x) :
    ∃ y, Runs p choosePiece v y ∧ Waiting a j c b x (i+1) y := by
  let q := num v "need"-num v "weight"
  have nq : (q:ℝ) = c.cdf b x - c.cdf b (c.e (i+1)) := by
    unfold q
    rw [Rat.cast_sub,f.need,f.weight,← c.segment (b:=b) hi (c.step i hi).le le_rfl]; ring
  have cap := h.capacity
  unfold room at cap
  have ok : bitsOK p.W q := by
    have edge := h.width.edges _ hi
    apply fits (n:=w+(m*(3*w+2)+(w+w)+1)+1) _ (by omega)
    rw [nq]
    exact h.target.sub ((h.width.area edge).add (h.bias.mul edge))
  have st : Runs p advance v (v.set "need" q) := .set rfl ok
  have d := (decision h f hi).not.mpr lt.not_ge
  exact ⟨_,fun t => .internal (by simp [Point.cursor,step,dispatch,choosePiece,d])
    rfl rfl (st t),f.same.set (by decide) _,f.axis,f.bias,nq,f.flag,lt.le⟩

theorem found (h : Ready p a j w c b x) (f : Loaded a j c b x i v) (hi : i < m)
    (leq : x ≤ c.e (i+1)) :
    ∃ y, Runs p choosePiece v y ∧ Same a y scratch ∧
      num y "found" = 1 ∧ (num y "inv":ℝ) = x := by
  let q := num v "start"+num v "need"/num v "height"
  have nq : (q:ℝ) = x := by
    unfold q
    rw [Rat.cast_add,Rat.cast_div,f.point,f.need,f.height,c.segment hi f.left leq,
      mul_div_cancel_left₀ _ (add_pos_of_pos_of_nonneg (c.positive _ hi) h.nonneg).ne']
    ring
  have cap := h.capacity
  unfold room at cap
  have ok : bitsOK p.W q := by
    apply fits (n:=w) _ (by omega)
    rw [nq];exact h.output
  have st : Runs p success v ((v.set "inv" q).set "found" 1) :=
    .cons (.set rfl ok) (.cons (.set rfl (fit_one _)) .skip)
  have d := (decision h f hi).mpr leq
  exact ⟨_,fun t => .internal (by simp [Point.cursor,step,dispatch,choosePiece,d])
    rfl rfl (st t),(f.same.set (s:="inv") (by decide) _).set (by decide) _,rfl,nq⟩

end FixedPoint.Online.Proof.Slices
