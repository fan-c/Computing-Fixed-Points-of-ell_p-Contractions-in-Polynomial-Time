import Machine.FnRespond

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

def lambdaCopy := times "f" (r "S") (put₂ "lambda" (r "j") (r "f") (Finite.phi (r "f")))
def lambdaScratch := ["f","2/lambda"]
def outputExpr := (1-r "mix")*Finite.node (r "site")+r "mix"*Finite.node (r "site"+1)
def savePoint := put "point" (r "j") outputExpr
def findScratch := "1/point" :: (interpolateNames ++ lambdaScratch)

structure Lambdas (a : Point S) (j n : ℕ) (v : Point S) : Prop where
  same : Same a v lambdaScratch
  keep : ∀ l k, l ≠ j → cell v "2/lambda" l k = cell a "2/lambda" l k
  put : ∀ i, i < n → cell v "2/lambda" j i = phiVal a i

theorem copyLambdas (count : num a "S" = n) (fuel : n ≤ p.K) (axis : num a "j" = j)
    (small : ∀ i < n, bitsOK p.W (phiVal a i)) :
    ∃ v, Runs p lambdaCopy a v ∧ Lambdas a j n v := by
  have len : ⌊val a.mem (r "S")⌋₊ = n := by rw [reg,count,Nat.floor_natCast]
  have init : Lambdas a j 0 a := ⟨.refl _,fun _ _ _ => rfl,by simp⟩
  apply iterate (R:=Lambdas a j) len fuel init
  intro i hi v g
  let z := v.set "f" i
  have f : Same a z lambdaScratch := g.same.set (by decide) _
  have addr : ⌊val z.mem (r "j")⌋₊ = j := by rw [reg,f.num _ (by decide),axis,Nat.floor_natCast]
  have ix : ⌊val z.mem (r "f")⌋₊ = i := Nat.floor_natCast _
  have atPhi : val z.mem (Finite.phi (r "f")) = phiVal a i := by
    change cell z "1/phi" ⌊val z.mem (r "f")⌋₊ 0 = _
    rw [ix];exact f.cell _ (by decide) _ _
  refine ⟨z.write ⟨"2/lambda",j,i,0⟩ (phiVal a i),.put addr ix rfl atPhi (small i hi),f.write (by decide) _ _ _,?_,?_⟩
  · intro l k ne
    rw [afterWrite,if_neg (by simp [ne])]
    exact g.keep _ _ ne
  intro k lt;rw [afterWrite]
  rcases Nat.lt_succ_iff_lt_or_eq.mp lt with h|h
  · rw [if_neg (by simp [h.ne])];exact g.put k h
  rw [h,if_pos (by simp)]

theorem readNode {idx : E} (g : InSpan (shape X) C a) (e : val a.mem idx = i) :
    (val a.mem (Finite.node idx):ℝ) = (shape X).nodeI C i := by
  change ((num a "ca"+num a "width"*min (val a.mem idx) (num a "cells")/num a "cells":ℚ):ℝ) = _
  rw [g.count,e,Rat.cast_add,Rat.cast_div,Rat.cast_mul,g.left,g.width,← Nat.cast_min,
    Rat.cast_natCast,Rat.cast_natCast,Shape.nodeI,Shape.pitchI];ring

theorem outPoint {t : (shape X).Site} (g : InSpan (shape X) C v) (m : Mixed X C t a v) :
    (val v.mem outputExpr:ℝ) = (shape X).xI C t := by
  have idx : val v.mem (r "site"+1) = ↑(t.i+1:ℕ) := by
    change num v "site"+1 = _
    rw [m.site,Nat.cast_succ]
  change (((1-num v "mix")*val v.mem (Finite.node (r "site"))+
    num v "mix"*val v.mem (Finite.node (r "site"+1)):ℚ):ℝ) = _
  rw [Rat.cast_add,Rat.cast_mul,Rat.cast_mul,Rat.cast_sub,Rat.cast_one,m.fraction,
    readNode (X:=X) (idx:=r "site") g m.site,readNode (X:=X) g idx];rfl

structure FoundSite (X : Data (Fin D)) (C : Span) (u : (shape X).Key → ℝ) (d : Fin D)
    (a v : Point S) : Prop where
  same : Same a v findScratch
  elsewhere : ∀ j, j ≠ d.val → cell v "1/point" j 0 = cell a "1/point" j 0 ∧
    ∀ k, cell v "2/lambda" j k = cell a "2/lambda" j k
  point : (cell v "1/point" d.val 0:ℝ) = (shape X).xI C ((shape X).respondI C u).val
  lambdas : ∀ k, (cell v "2/lambda" d.val (keyPos (shape X) k):ℝ) =
    (shape X).φI C ((shape X).respondI C u).val k

set_option maxHeartbeats 1600000 in
theorem findSite (g : Probe p X B C d u₁ a) (avail : Available p (scale X) (B.W 1)) :
    ∃ v, Runs p Finite.findPoint a v ∧ FoundSite X C u₁ d a v := by
  obtain ⟨u,rn,m⟩ := respond g avail
  have h := g.copy m.same (by decide)
  let z := u.write ⟨"1/point",d.val,0,0⟩ (val u.mem outputExpr)
  have ad : ⌊val u.mem (r "j")⌋₊ = d.val := by rw [reg,h.axis,Nat.floor_natCast]
  have eq := outPoint h.dims m
  have save : Runs p savePoint u z := .put ad rfl rfl rfl
    (store (g.budget.cap (by decide)) g.widths.point eq)
  have paid : ∀ i < dim (shape X), bitsOK p.W (phiVal z i) := by
    refine visitKey (shape X) (P:=fun i => bitsOK p.W (phiVal z i)) ?_
    intro k
    exact store (g.budget.cap (by decide)) (g.widths.lambda k) (m.vector k)
  have room : dim (shape X) ≤ p.K := by
    rw [dimEq];exact (Tariff.Finite.fits X).basis.trans g.budget.fuel
  obtain ⟨v,go,c⟩ := copyLambdas (a:=z) h.len room h.axis paid
  have frame : Same a z findScratch := (m.same.more (by decide)).write (by decide) _ _ _
  refine ⟨v,(rn.append (.cons save (.cons go .nil))).blockRun,frame.trans (c.same.more (by decide)),
    ?_,?_,?_⟩
  · intro j ne
    constructor
    · rw [c.same.cell _ (by decide)];unfold z
      rw [afterWrite,if_neg (by simp [ne]),m.same.cell _ (by decide)]
    intro k
    rw [c.keep _ _ ne];exact m.same.cell "2/lambda" (by decide) _ _
  · rw [c.same.cell _ (by decide)];unfold z;rw [afterWrite,if_pos (by simp),eq]
  intro k
  rw [c.put _ (key_bound k)]
  exact m.vector k

end FixedPoint.Online.Proof.Rational
