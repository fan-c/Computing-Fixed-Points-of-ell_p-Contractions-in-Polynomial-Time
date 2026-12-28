import Machine.FnInnerWidth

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

def atKey (X : Data (Fin D)) (d : Fin D) (i : (shape X).Key) :=
  1 + d.val * dim (shape X) + keyPos (shape X) i

structure Probe (p : Env S) (X : Data (Fin D)) (B : Band (Tariff.Finite.capacity X))
    (C : Span) (d : Fin D) (q : (shape X).Key → ℝ) (v : Point S) : Prop where
  budget : Budget p X B
  const : Constants p X v
  widths : SiteSizes X B C q
  parts : Pieces (shape X) C (B.W 1) v
  dims : InSpan (shape X) C v
  axis : num v "j" = d.val
  values : ∀ k, (Check.part v.mem.reply (atKey X d k):ℝ) = q k

def probeNames := ["j","1/gap","half","1/startOf","1/endOf"] ++ cellKeys ++ keys
def evalNames := ["f","dot"] ++ allVertex
def evalArg := at₁ "vertex" (r "f") * ans (1+r "j"*r "S"+r "f")

theorem Probe.copy {names : List String} (g : Probe p X B C d u₁ a)
    (f : Same a v names) (ok : ∀ s ∈ probeNames, s ∉ names) : Probe p X B C d u₁ v := by
  have c := g.const.frame f (fun s t => ok s (List.mem_append_right _ t)) (ok _ (by decide))
  have L := f.cell "1/startOf" (ok _ (by decide))
  have R := f.cell "1/endOf" (ok _ (by decide))
  have keep (s) (hs : s ∈ probeNames) : num v s = num a s := f.num _ (ok s hs)
  refine ⟨g.budget,c,g.widths,⟨(keep _ (by decide)).trans g.parts.half,
    (keep _ (by decide)).trans g.parts.cells,?_,?_,?_,g.parts.bits⟩,⟨?_,?_,?_,?_⟩,
    (keep _ (by decide)).trans g.axis,fun k => by rw [f.reply,g.values]⟩
  · intro t;unfold Selection.left;rw [L];exact g.parts.start t
  · intro t;unfold Selection.right;rw [R];exact g.parts.stop t
  · intro t;unfold Selection.left Selection.right;rw [L,R];exact g.parts.narrow t
  · rw [keep _ (by decide),g.dims.left]
  · rw [keep _ (by decide),g.dims.right]
  · rw [keep _ (by decide),g.dims.width]
  rw [keep _ (by decide),g.dims.count]

theorem Probe.len (g : Probe p X B C d u₁ a) : num a "S" = dim (shape X) := by
  rw [dimEq];exact g.const.basis

theorem Probe.index (g : Probe p X B C d u₁ a) (k : (shape X).Key)
    (addr : num a "f" = (digitsOf (shape X) k).val) :
    ⌊val a.mem (1+r "j"*r "S"+r "f")⌋₊ = atKey X d k := by
  change ⌊(1:ℚ)+num a "j"*num a "S"+num a "f"⌋₊ = _
  rw [g.axis,g.len,addr,digitsOf_val,← Nat.cast_one (R:=ℚ),← Nat.cast_mul,
    ← Nat.cast_add,← Nat.cast_add,Nat.floor_natCast];rfl

set_option maxHeartbeats 1600000 in
theorem valueAt {idx : E} (g : Probe p X B C d u₁ a) (input : val a.mem idx = i) :
    ∃ v, Runs p (Finite.valueAt idx) a v ∧ Same a v evalNames ∧
      (num v "dot":ℝ) = readVertex X C u₁ i := by
  have h := g.budget
  have fit := Tariff.Finite.fits X
  have len : dim (shape X) ≤ (Tariff.Finite.capacity X).H := by rw [dimEq];exact fit.basis
  have size := (reserve B 1 _ fit.degree).trans (h.cap (by decide))
  obtain ⟨u,rn,f,values⟩ := vertex (p:=p) g.parts input g.const.degree g.len
    (len.trans h.fuel) (len.trans h.digit) size
  let z := u.set "dot" 0
  have frame : Same a z evalNames := (f.more (by decide)).set (by decide) _
  have cnt : ⌊val z.mem (r "S")⌋₊ = dim (shape X) := by
    rw [reg,frame.num _ (by decide),g.len,Nat.floor_natCast]
  let L (j : (shape X).Key) := (shape X).φ₀I C i j * u₁ j
  have arg (k : (shape X).Key) (v : Point S) (c : Same z v ["f","dot"])
      (e : num v "f" = (digitsOf (shape X) k).val) : (val v.mem evalArg:ℝ) = L k := by
    have s := g.copy (frame.trans (c.more (by decide))) (by decide)
    change ((cell v "1/vertex" ⌊num v "f"⌋₊ 0 *
      Check.part v.mem.reply ⌊val v.mem (1+r "j"*r "S"+r "f")⌋₊:ℚ):ℝ) = _
    rw [s.index k e,e,digitsOf_val,Nat.floor_natCast,c.cell _ (by decide),Rat.cast_mul]
    exact congrArg₂ (·*·) (values k) (s.values k)
  have width (k) : Short (64*B.W 8) (L k) :=
    ((g.widths.vertex i k).mul ((g.widths.center k).up (B.mono (by decide : 7 ≤ 8)))).up (by omega)
  obtain ⟨v,go,c,output⟩ := series (p:=p) (s:="f") (t:="dot") (e:=evalArg) (l:=8)
    B (digitsOf (shape X)) (by decide) cnt (len.trans h.fuel) len (h.cap (by decide))
    (show (num z "dot":ℝ) = 0 from Rat.cast_zero) (Bits.zero.up (by omega)) width arg
  rw [zero_add] at output
  exact ⟨v,rn.cons ((Runs.set (a:=u) (n:="dot") (e:=0) rfl (fit_zero _)).cons (go.cons Runs.skip)),
    frame.trans (c.more (by decide)),output⟩

end FixedPoint.Online.Proof.Rational
