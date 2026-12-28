import Machine.FnSlab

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

def packNames := ["j","g","perp","2/face","f","1/wire"]
def packCmd := block (perpCmd ++ [perpSave,sendSlab])

structure Packing (p : Env S) [NeZero p.x.d] (P : Problem (Fin p.x.d)) (level : ℕ)
    (z : Bank (Design.scale (rounded P p.x.snap)) (n+1))
    (k : Fin p.x.d → Fin (scale (rounded P p.x.snap)).N)
    (x : Inner.Key (scale (rounded P p.x.snap)).shape → ℝ) (m : ℕ)
    (a : Point S) (i : ℕ) (v : Point S) : Prop where
  same : Same a v packNames
  old : ∀ t < m, ∀ d, cell v "2/face" t d = cell a "2/face" t d
  head : wire v 0 = 0
  rows : ∀ d : Fin p.x.d, d.val < i → let X := rounded P p.x.snap
    (cell v "2/face" m d.val:ℝ) = normalVal (p:=p) X z.view k x d ∧
    ∀ f, (wire v (sliceOff (p:=p) X d+keyPos (scale X).shape f):ℝ) = gradVal (p:=p) X z.view k x d f

theorem Evaluated.face (g : Evaluated p P level z ms q k₁ ts x₁ a)
    (h : Budget p (rounded P p.x.snap) (boardWidth p P level)) (j : Fin p.x.d) :
    FaceInput p P level z ms q k₁ x₁ j ts.length a :=
  ⟨g.pre.trials.base,g.pre.index,g.pre.site j,g.stored j,g.pre.residualWidth h j⟩

set_option maxHeartbeats 2400000 in
theorem packAxis (h : Budget p (rounded P p.x.snap) (boardWidth p P level))
    (g : Evaluated p P level z ms q k₁ ts x₁ a)
    (r₀ : Packing p P level z k₁ x₁ ts.length a d.val v) :
    ∃ y, Runs p packCmd (v.set "j" d.val) y ∧ Packing p P level z k₁ x₁ ts.length a (d.val+1) y := by
  let X := rounded P p.x.snap
  let b := v.set "j" d.val
  have f : Same a b packNames := r₀.same.set (by decide) _
  have c := (g.face h d).copy f (by decide)
  obtain ⟨u,r₁,fr,gg,pe⟩ := c.project rfl h
  have axis : num u "j" = d.val := fr.num _ (by decide)
  have idx := (fr.num _ (by decide)).trans c.index
  let w := u.write ⟨"2/face",ts.length,d.val,0⟩ (num u "perp")
  have r₂ : Runs p perpSave u w := .put (by rw [reg,idx,Nat.floor_natCast])
    (by rw [reg,axis,Nat.floor_natCast]) rfl rfl (store (h.cap (by decide)) c.narrow pe)
  have fw : Same a w packNames := (f.trans (fr.more (by decide))).write (by decide) _ _ _
  obtain ⟨y,r₃,t⟩ := ((g.face h d).copy fw (by decide)).send h axis gg pe
  have read (i j) : cell y "2/face" i j = if i=ts.length ∧ j=d.val then num u "perp"
      else cell v "2/face" i j := by
    rw [t.same.cell _ (by decide)]
    unfold w;rw [afterWrite,fr.cell _ (by decide)]
    simp only [true_and];rfl
  have keep (i) (hi : i < sliceOff (p:=p) X d) : wire y i = wire v i :=
    (t.old _ hi).trans (fr.cell "1/wire" (by decide) _ _)
  refine ⟨y,(r₁.append (.cons r₂ (.cons r₃ .nil))).blockRun,fw.trans (t.same.more (by decide)),?_,
    (keep 0 (by unfold sliceOff;omega)).trans r₀.head,?_⟩
  · intro i lt j
    rw [read,if_neg (by simp [lt.ne]),r₀.old i lt]
  intro j lt
  rcases Nat.lt_succ_iff_lt_or_eq.mp lt with e|e
  · refine ⟨by rw [read,if_neg (by simp [e.ne])];exact (r₀.rows _ e).1,?_⟩
    intro k
    have c₁ := Nat.mul_le_mul_right (dim (scale X).shape) (show j.val+1 ≤ d.val from e)
    rw [Nat.succ_mul] at c₁
    have c₂ := key_bound (s:=(scale X).shape) k
    refine (congrArg Rat.cast (keep _ ?_)).trans ((r₀.rows j e).2 k)
    unfold sliceOff X at *;omega
  have eq : j=d := Fin.ext e
  subst j
  exact ⟨by rw [read,if_pos ⟨rfl,rfl⟩];exact pe,fun k => t.entries k (key_bound k)⟩

end FixedPoint.Online.Proof.Rational
