import Machine.NumUpdate

noncomputable section
namespace FixedPoint.Online.Proof.Walk
open One One.Paper Bits.Signed Tariff.Signed.Tape Cells Selection Bits Finset Check
variable {S : Type} {p : Env S} [NeZero p.x.d] {P : One.Input (Fin p.x.d)}
  {w : Fin p.x.d → Raw} {a v : Point S} {t level : ℕ}

variable {u : Point S} {i m : ℕ} {g : Bundle (p:=p) P w} {order : Ranks a m g.c.A}
  {k : g.c.A}

open Slices

def scalars := ["d","eps","steps","gamma","h","q","factor","cutoff","B","grid","snap","limit"]

theorem Header.reaxis {l : ℕ} {b : Fin p.x.d → Raw} (h : Header p P t w a)
    (f : ∀ s ∈ scalars, num v s = num a s)
    (new : ∀ j : Fin p.x.d, axisData v j l (b j)) : Header p P l b v := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,new⟩
  · rw [f _ (by decide),h.dim]
  · rw [f _ (by decide),h.accuracy]
  · rw [f _ (by decide),h.steps]
  · rw [f _ (by decide),h.gamma]
  · rw [f _ (by decide),h.spacing]
  · rw [f _ (by decide),h.ratio]
  · rw [f _ (by decide),h.factor]
  · rw [f _ (by decide),h.cutoff]
  · rw [f _ (by decide),h.digits]
  · rw [f _ (by decide),h.grid]
  · rw [f _ (by decide),h.mode]
  · rw [f _ (by decide),h.limit]

omit [NeZero p.x.d] in
theorem retainAxis {r : Raw} (h : axisData a i t r)
    (e : ∀ s ∈ axisNames, ∀ k, cell v s i k = cell a s i k) : axisData v i t r := by
  unfold axisData
  simp only [e "2/edge" (by decide),e "2/u" (by decide),e "1/Z" (by decide),e "1/m" (by decide)]
  exact h

theorem oneAxis (size : Fits (p:=p) P level) (stock : Stock P w t)
    (j : Fin p.x.d) (h : axisData a j t (w j)) (edges : Extremes (p:=p) a g)
    (axis : num a "j" = j.val) :
    ∃ v, Runs p updateOne a v ∧ Keeps a v j updateKeys ∧
      axisData v j (t+1) (next w g.box j) := by
  obtain ⟨m,c,f⟩ := chart h
  let D := scaleD p P level
  let b := Tariff.Signed.capacity P
  have cap : m+2 ≤ b.H := by
    have e := f.len
    have o := (Tariff.Signed.fits P).outer
    have q := stock.live.time
    unfold b;omega
  let W := spanBits P + rounds P
  have total := seedBound p P level
  unfold seedSize at total
  have wide : W ≤ D.W 0 := by unfold W D;omega
  have use (n : ℕ) (hn : n ≤ m+2) : Slices.room n W ≤ p.W := by
    refine le_trans ?_ ((enlarge D 0).trans (size.high (by decide)))
    have e := Nat.mul_le_mul (hn.trans cap) (show 3*W+2 ≤ 64*D.W 0+64 by omega)
    unfold Slices.room
    unfold b at e;omega
  have z : Slices.Valid c (w j) t W (next w g.box j).p.marks := by
    refine ⟨f.width stock,fromArea f.mass,?_,f.ht⟩
    intro i hi hi'
    have old := f.marks i hi hi'
    simp [Bits.Signed.next,Raw.step,Axis.update,old]
  have l := (locationBound stock (g.grid (g.lo j).val) j).up (Nat.le_add_right _ (rounds P))
  have r := (locationBound stock (g.grid (g.hi j).val) j).up (Nat.le_add_right _ (rounds P))
  exact updateAxis (I:=g.box j) f.reads z f.len (cap.trans size.limits.1) (cap.trans size.limits.2) use
    (le_trans stock.live.time (Nat.le_add_left _ _)) axis
    (j.isLt.le.trans (Nat.le_of_succ_le size.dims.2)) (edges.points j).1 (edges.points j).2 l r

structure Refreshed (a : Point S) (t : ℕ) (g : Bundle (p:=p) P w) (i : ℕ) (v : Point S) : Prop where
  constants : ∀ s ∈ scalars, num v s = num a s
  box : Extremes (p:=p) v g
  done : ∀ j : Fin p.x.d, j.val < i → axisData v j (t+1) (next w g.box j)
  todo : ∀ j : Fin p.x.d, i ≤ j.val → axisData v j t (w j)

theorem doubleAll (size : Fits (p:=p) P level) (stock : Stock P w t)
    (head : Header p P t w a) (edges : Extremes (p:=p) a g) :
    ∃ v, Runs p Signed.doubleIntervals a v ∧ StoredAxes p P (t+1) (next w g.box) v := by
  have len : ⌊val a.mem (r "d")⌋₊ = p.x.d := by rw [reg,head.dim,Nat.floor_natCast]
  have init : Refreshed (p:=p) a t g 0 a :=
    ⟨fun _ _ => rfl,edges,fun _ h => by omega,fun j _ => head.axes j⟩
  have body (i : ℕ) (hi : i < p.x.d) (u : Point S) (h : Refreshed (p:=p) a t g i u) :
      ∃ v, Runs p updateOne (u.set "j" i) v ∧ Refreshed (p:=p) a t g (i+1) v := by
    let b := u.set "j" i
    let j : Fin p.x.d := ⟨i,hi⟩
    have ax : axisData b i t (w j) := by
      apply retainAxis (h.todo j le_rfl)
      intro s hs k
      have ne : s ≠ "j" := by rintro rfl;exact (by decide : "j" ∉ axisNames) hs
      unfold b;rw [afterSet,if_neg (by tauto)]
    have ext : Extremes (p:=p) b g := ⟨fun l => h.box.points l⟩
    obtain ⟨v,run,fr,updated⟩ := oneAxis size stock j ax ext rfl
    have same : Keeps u v i ("j"::updateKeys) :=
      ((Keeps.refl u).set (s:="j") (by decide) (by decide) _).trans (fr.more (by decide))
    have other (l : Fin p.x.d) (ne : l.val ≠ i) :
        ∀ s ∈ axisNames, ∀ k, cell v s l.val k = cell u s l.val k :=
      fun s hs k => same s _ k (.inr ⟨hs,ne⟩)
    refine ⟨v,run,⟨?_,⟨?_⟩,?_,?_⟩⟩
    · intro s hs
      exact (same.num s ((by decide : ∀ s ∈ scalars, s ∉ "j"::updateKeys) s hs)).trans
        (h.constants _ hs)
    · intro l
      unfold lower upper
      rw [same.cell "1/lo" (by decide),same.cell "1/hi" (by decide)]
      exact h.box.points l
    · intro l hl
      by_cases e : l.val = i
      · rw [show l=j from Fin.ext e];exact updated
      exact retainAxis (h.done l (by omega)) (other l e)
    · intro l hl
      exact retainAxis (h.todo l (by omega)) (other l (by omega))
  obtain ⟨v,run,f⟩ := iterate (R:=Refreshed (p:=p) a t g) (s:="j") len
    (Nat.le_of_succ_le size.dims.1) init body
  exact ⟨v,run,(head.reaxis f.constants (fun j => f.done _ j.isLt)).stored⟩

/-- All arithmetic of the support screen and the exact continuous
density update. In particular, no condition on LP tie choices. -/
def densityMath (size : Fits (p:=p) P level) (eps : (p.x.eps:ℝ) = P.ε) :
    DensityMath p P where
  box := boxed p P
  scan := by
    intro i w s a stock slot g ord pos
    exact scanMath (g:=g) size eps stock slot.1.head slot.2.2.count ord pos
  update := by
    intro i w g a stock box _
    obtain ⟨h,x⟩ := box a rfl
    exact doubleAll size stock h x

end FixedPoint.Online.Proof.Walk
