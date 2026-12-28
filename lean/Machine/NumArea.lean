import Machine.NumDouble

noncomputable section
namespace FixedPoint.Online.Proof.Slices
open One.Paper Bits.Signed Bits Cells Selection
variable {S : Type} {p : Env S} {a v u : Point S} {m n i j k w : ℕ}
  {c : Curve m} {x : ℝ}

open Finset

def Curve.subtotal (c : Curve m) (x : ℝ) (i : ℕ) :=
  ∑ j ∈ range i, c.u j*max 0 (min x (c.e (j+1))-c.e j)

theorem Width.subtotal (h : Width c w) (s : Short w x) (k : i ≤ m) :
    Short (room m w) (c.subtotal x i) := by
  have bound := Short.sum (range i) (fun j => c.u j*max 0 (min x (c.e (j+1))-c.e j))
    (n:=3*w+1) (fun j hj => by
      have l : j < m := (mem_range.mp hj).trans_le k
      exact ((h.heights _ l).mul (widthPos ((widthMin s (h.edges _ l)).sub
        (h.edges j l.le)))).up (by omega))
  rw [card_range] at bound
  exact bound.up ((Nat.mul_le_mul_right (3*w+2) k).trans (by unfold room;omega))

def areaKeys := ["area","ja","endpt","piece"]
def areaStep := inc "area" (ht (r "ja") (r "piece") *
    hi 0 (lo (r "endpt") (edge (r "ja") (r "piece"+1))-edge (r "ja") (r "piece")))

theorem areaRun {e : E} (g : Reads a j c) (width : Width c w)
    (axis : num a "j" = j) (arg : (val ((a.set "area" 0).set "ja" j).mem e:ℝ) = x)
    (small : Short w x) (fuel : m ≤ p.K) (cap : room m w ≤ p.W) (index : j ≤ p.W) :
    ∃ v, Runs p (areaTo (r "j") e) a v ∧ Same a v areaKeys ∧
      (num v "area":ℝ) = c.area x ∧ bitsOK p.W (num v "area") := by
  let y := val ((a.set "area" 0).set "ja" j).mem e
  let b := ((a.set "area" 0).set "ja" j).set "endpt" y
  let R (i : ℕ) (v : Point S) := Same a v areaKeys ∧ num v "ja" = j ∧
    (num v "endpt":ℝ) = x ∧ (num v "area":ℝ) = c.subtotal x i
  have fit : bitsOK p.W y := fits (arg.symm ▸ small) (by unfold room at cap;omega)
  have init : R 0 b :=
    ⟨(((Same.refl a).set (s:="area") (by decide) _).set (s:="ja")
      (by decide) _).set (by decide) _,rfl,arg,by
      rw [show num b "area" = 0 from rfl];simp [Curve.subtotal]⟩
  have countM : ⌊val b.mem count⌋₊ = m := by
    change ⌊cell a "1/m" ⌊(j:ℚ)⌋₊ 0⌋₊ = _
    rw [Nat.floor_natCast,g.len,Nat.floor_natCast]
  have body (i : ℕ) (hi : i < m) (v : Point S) (pre : R i v) :
      ∃ u, Runs p areaStep (v.set "piece" i) u ∧ R (i+1) u := by
    obtain ⟨fr,ix,en,sub⟩ := pre
    let q := num v "area" + cell v "2/u" j i *
      max 0 (min (num v "endpt") (cell v "2/edge" j (i+1)) - cell v "2/edge" j i)
    have data := g.frame fr (by decide)
    have valQ : (q:ℝ) = c.subtotal x (i+1) := by
      unfold q
      rw [Rat.cast_add,Rat.cast_mul,Rat.cast_max,Rat.cast_zero,Rat.cast_sub,Rat.cast_min,
        sub,en,data.ht _ hi,data.edge _ hi,data.edge _ hi.le]
      unfold Curve.subtotal
      rw [sum_range_succ]
    have pass : bitsOK p.W q := fits (valQ.symm ▸ width.subtotal small hi) cap
    refine ⟨(v.set "piece" i).set "area" q,Runs.set ?_ pass,
      (fr.set (s:="piece") (by decide) _).set (by decide) _,ix,en,valQ⟩
    change num v "area"+cell v "2/u" ⌊num v "ja"⌋₊ ⌊(i:ℚ)⌋₊ *
      max 0 (min (num v "endpt") (cell v "2/edge" ⌊num v "ja"⌋₊ ⌊(i:ℚ)+1⌋₊) -
        cell v "2/edge" ⌊num v "ja"⌋₊ ⌊(i:ℚ)⌋₊) = _
    rw [ix,Nat.floor_natCast,Nat.floor_natCast,← Nat.cast_succ,Nat.floor_natCast]
  obtain ⟨v,run,same,_,_,answer⟩ := iterate (s:="piece") (R:=R) countM fuel init body
  have ok : bitsOK p.W (num v "area") := fits (answer.symm ▸ width.subtotal small le_rfl) cap
  refine ⟨v,.cons (.set rfl (fit_zero _)) (.cons (.set ?_ (fit_nat (p:=p) index))
    (.cons (.set rfl fit) (run.cons .skip))),same,answer,ok⟩
  exact axis

def sumKeys := "1/Z"::areaKeys

theorem recountRun (g : Reads a j c) (width : Width c w) (axis : num a "j" = j)
    (fuel : m ≤ p.K) (cap : room m w ≤ p.W) (index : j ≤ p.W) :
    ∃ v, Runs p (recount (r "j")) a v ∧ Keeps a v j sumKeys ∧
      Reads v j c ∧ (cell v "1/Z" j 0:ℝ) = c.area 1 := by
  obtain ⟨b,run,f,area,ok⟩ := areaRun (e:=1) (x:=1) g width axis
    (by change ((1:ℚ):ℝ) = 1;norm_num) (Bits.one.up (Nat.zero_le _)) fuel cap index
  let v := b.write ⟨"1/Z",j,0,0⟩ (num b "area")
  have putZ : Runs p (put "Z" (r "j") (r "area")) b v := by
    refine Runs.put ?_ rfl rfl rfl ok
    rw [reg,f.num _ (by decide),axis,Nat.floor_natCast]
  have fr : Keeps a v j sumKeys :=
    ((Keeps.fromSame f (by decide)).more (by decide)).write (by decide) _ _
  refine ⟨v,run.cons (.cons putZ .skip),fr,⟨(fr.cell "1/m" (by decide) _ _).trans g.len,?_,?_⟩,?_⟩
  · intro i hi;rw [fr.cell _ (by decide),g.edge _ hi]
  · intro i hi;rw [fr.cell _ (by decide),g.ht _ hi]
  · simp [v,afterWrite,area]

end FixedPoint.Online.Proof.Slices
