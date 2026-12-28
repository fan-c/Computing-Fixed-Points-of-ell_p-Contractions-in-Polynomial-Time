import Machine.NumArea

noncomputable section
namespace FixedPoint.Online.Proof.Slices
open One.Paper Bits.Signed Bits Cells Selection
variable {S : Type} {p : Env S} {a v u : Point S} {m n i j k w : ℕ}
  {c : Curve m} {x : ℝ}

open Walk
variable {t : ℕ} {raw : Raw} {I : Interval}

theorem toData (g : Reads a j c) (f : Valid c raw t w raw.p.marks)
    (sz : m ≤ 1+2*t) (z : (cell a "1/Z" j 0:ℝ) = c.area 1) : axisData a j t raw := by
  have positive : 0 < m := by
    by_contra! e
    have bad := c.last
    rw [congrArg c.e (show m=0 by omega),c.first] at bad
    exact zero_ne_one bad
  rw [f.affine.area (by simp : (1:ℝ) ∈ Set.Icc (0:ℝ) 1),raw.p.one,mul_one] at z
  refine ⟨z,m,g.len,positive,sz,?_,?_,?_,?_,?_,?_⟩
  · exact (g.edge _ (Nat.zero_le _)).trans c.first
  · exact (g.edge _ le_rfl).trans c.last
  · intro i hi
    exact lt_of_eq_of_lt (g.edge _ hi.le) ((c.step i hi).trans_eq (g.edge _ hi).symm)
  · intro i h hi
    dsimp only
    rw [g.edge _ hi.le];exact f.marks _ h hi
  · intro i hi
    obtain ⟨k,h,e⟩ := f.ht _ hi
    exact ⟨k,h,(g.ht _ hi).trans e⟩
  intro x hx
  rw [← f.affine.area hx]
  refine Finset.sum_congr rfl ?_
  intro i hi
  have e := Finset.mem_range.mp hi
  dsimp only
  rw [g.ht _ e,g.edge _ e,g.edge _ e.le]

def updateKeys := ["left","right"] ++ insertKeys ++ bumpKeys ++ sumKeys
def updateOne := block [
  set "left" (at₁ "lo" (r "j")),set "right" (at₁ "hi" (r "j")),
  insertKnot (r "j") (r "left"),insertKnot (r "j") (r "right"),
  bumpLoop,recount (r "j")]

theorem updateAxis (g : Reads a j c) (f : Valid c raw t w (raw.step I).p.marks)
    (size : m ≤ 1+2*t) (fuel : m+2 ≤ p.K) (capacity : m+2 ≤ p.W)
    (room : ∀ n, n ≤ m+2 → Slices.room n w ≤ p.W) (ticks : t+1 ≤ w)
    (axis : num a "j" = j) (index : j ≤ p.W)
    (l : (lower a j:ℝ) = I.l) (rgt : (upper a j:ℝ) = I.r)
    (low : Short w I.l) (high : Short w I.r) :
    ∃ v, Runs p updateOne a v ∧ Keeps a v j updateKeys ∧ axisData v j (t+1) (raw.step I) := by
  have cap : w ≤ p.W := by
    have z := room 0 (by omega)
    unfold Slices.room at z;omega
  let b := (a.set "left" (lower a j)).set "right" (upper a j)
  have go : Front p [set "left" (at₁ "lo" (r "j")),set "right" (at₁ "hi" (r "j"))] a b := by
    refine .cons (.set ?_ (fits (l.symm ▸ low) cap)) (.cons (.set ?_ (fits (rgt.symm ▸ high) cap)) .nil)
    · change lower a ⌊num a "j"⌋₊ = _
      rw [axis,Nat.floor_natCast]
    · change upper a ⌊num a "j"⌋₊ = _
      rw [axis,Nat.floor_natCast]
  have s : Same a b ["left","right"] :=
    ((Same.refl _).set (s:="left") (by decide) _).set (by decide) _
  have markL : I.l ∈ (raw.step I).p.marks := by simp [Raw.step,Axis.update]
  have markR : I.r ∈ (raw.step I).p.marks := by simp [Raw.step,Axis.update]
  have start := g.frame s (by decide)
  obtain ⟨d,m₁,c₁,one,f₁,g₁,k₁,h₁,left,_⟩ := insertPoint (axis:=r "j") (value:=r "left")
    start f (by omega) (by omega) cap axis index l ⟨I.low,I.order.trans I.high⟩ markL low
  have ad : num d "j" = j := (f₁.num _ (by decide)).trans axis
  have rd : (num d "right":ℝ) = I.r := by rw [f₁.num _ (by decide)];exact rgt
  obtain ⟨e,m₂,c₂,two,f₂,g₂,k₂,h₂,right,old⟩ := insertPoint (axis:=r "j") (value:=r "right")
    g₁ h₁ (by omega) (by omega) cap ad index rd ⟨I.low.trans I.order,I.high⟩ markR high
  have f₀ := f₁.trans f₂
  have ae : num e "j" = j := (f₀.num _ (by decide)).trans axis
  have le : (num e "left":ℝ) = I.l := by rw [f₀.num _ (by decide)];exact l
  have re : (num e "right":ℝ) = I.r := by rw [f₀.num _ (by decide)];exact rgt
  have final := doubleValid (I:=I) h₂ (old _ left) right ticks
  obtain ⟨u,mul,fr,read⟩ := doubleRun ae le re g₂ final.width cap (by omega : m₂ ≤ p.K)
  have au := (fr.num "j" (by decide)).trans ae
  obtain ⟨v,sum,ff,res,z⟩ := recountRun read final.width au (by omega) (room _ (by omega)) index
  refine ⟨v,(go.append (.cons one (.cons two (.cons mul (.cons sum .nil))))).blockRun,?_,
    toData res final (by omega) z⟩
  exact ((((Keeps.fromSame s (by decide)).more (by decide)).trans (f₀.more (by decide))).trans
    (fr.more (by decide))).trans (ff.more (by decide))

end FixedPoint.Online.Proof.Slices
