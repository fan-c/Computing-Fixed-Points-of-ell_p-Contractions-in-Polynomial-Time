import Machine.FnDotTable

noncomputable section
namespace FixedPoint.Online.Proof.Rational
open Bits Cells Selection RatGame
variable {S : Type} {p : Env S} {a v u : Point S} {m n i j k w : ℕ}
  {b : Tariff.Size} {D : Band b} {x y r₀ : ℝ}

open Design
variable {D : ℕ} [NeZero D] {X : Data (Fin D)} {B : Band (Tariff.Finite.capacity X)}
  {b₀ : FixedPoint.State (Fin D)} {w₀ : View b₀} {d : Fin D} {t : (Design.scale X).Mark}
  {l : Hyp (Fin D)}

open Games
variable {q : View.Key (scale X) → ℝ} {e : (scale X).Edge}

def rowCmd := block (payAll ++ [put₂ "chi" (r "j") (r "e") 1,
  put₂ "rowNorm" (r "j") (r "e") (r "norm"),times "u" (r "hyps") unitCmd])
def rowNames := payNames ++ ["2/chi","2/rowNorm","3/unit"]

structure ReadLine (X : Data (Fin D)) (w : View b₀) (q : View.Key (scale X) → ℝ)
    (d : Fin D) (e : (scale X).Edge) (a : Point S) : Prop where
  raw : ∀ l, (response a l d.val e.val:ℝ) = line X w q d e l
  norm : (cell a "2/rowNorm" d.val e.val:ℝ) = Flip.norm (line X w q d e)
  unit : ∀ l, (unitAt a l d.val e.val:ℝ) = Flip.unitVec (line X w q d e) l

def InitialLine (X : Data (Fin D)) (w : View b₀) (q : View.Key (scale X) → ℝ)
    (d : Fin D) (e : (scale X).Edge) (a : Point S) :=
  ReadLine X w q d e a ∧ cell a "2/chi" d.val e.val = 1

structure NewLine (X : Data (Fin D)) (w : View b₀) (q : View.Key (scale X) → ℝ)
    (d : Fin D) (e : (scale X).Edge) (a v : Point S) : Prop where
  same : Same a v rowNames
  hold : ∀ j k, j ≠ d ∨ k ≠ e → InitialLine X w q j k a → InitialLine X w q j k v
  here : InitialLine X w q d e v

set_option maxHeartbeats 1800000 in
theorem computeLine (h : Budget p X B) (size : Rates X B w₀ q) (g : DotInput p X w₀ q d e a) :
    ∃ v, Runs p rowCmd a v ∧ NewLine X w₀ q d e a v := by
  obtain ⟨u,pay,c,norm⟩ := Readers h size g
  let v := u.write ⟨"2/chi",d.val,e.val,0⟩ 1
  let y := v.write ⟨"2/rowNorm",d.val,e.val,0⟩ (num u "norm")
  have f : Same a y rowNames := ((c.same.more (by decide)).write (by decide) _ _ _).write
    (by decide) _ _ _
  have j : ⌊val u.mem (r "j")⌋₊ = d.val := by rw [reg,c.same.num _ (by decide),g.axis,Nat.floor_natCast]
  have k : ⌊val u.mem (r "e")⌋₊ = e.val := by rw [reg,c.same.num _ (by decide),g.edge,Nat.floor_natCast]
  have put : Front p [put₂ "chi" (r "j") (r "e") 1,
      put₂ "rowNorm" (r "j") (r "e") (r "norm")] u y :=
    .cons (.put j k rfl rfl (fit_one _)) (.cons (.put j k rfl rfl
      (store (h.cap (by decide)) c.width rfl)) .nil)
  obtain ⟨z,w,done⟩ := units h size (g.copy f (by decide)) (fun l => c.seen l (hypBound l)) norm
  have form : Same a z rowNames := f.trans (done.same.more (by decide))
  have rAt (l : Hyp (Fin D)) (i j) : response z l i j = response u l i j :=
    done.same.heap _ (by decide) _ _ _
  have nAt (i j) : cell z "2/rowNorm" i j =
      if i=d.val ∧ j=e.val then num u "norm" else cell a "2/rowNorm" i j := by
    rw [done.same.cell _ (by decide)]
    unfold y v;simp [afterWrite,c.same.cell "2/rowNorm" (by decide)]
  have sAt (i j) : cell z "2/chi" i j =
      if i=d.val ∧ j=e.val then 1 else cell a "2/chi" i j := by
    rw [done.same.cell _ (by decide)]
    unfold y v;simp [afterWrite,c.same.cell "2/chi" (by decide)]
  refine ⟨z,(pay.append (put.append (.cons w .nil))).blockRun,form,?_,
    ⟨fun l => by rw [rAt,c.seen _ (hypBound l)],by rw [nAt,if_pos (by simp),norm],
      fun l => done.done l (hypBound l)⟩,by rw [sAt,if_pos (by simp)]⟩
  intro j k diff old
  have ne : j.val ≠ d.val ∨ k.val ≠ e.val := by simp [Fin.val_inj];exact diff
  have no : ¬ (j.val=d.val ∧ k.val=e.val) := fun r => ne.elim (· r.1) (· r.2)
  refine ⟨⟨fun l => by rw [rAt,c.outside _ _ _ ne,old.1.raw],
    by rw [nAt,if_neg no,old.1.norm],?_⟩,by rw [sAt,if_neg no,old.2]⟩
  intro l
  rw [done.outside _ _ _ ne]
  exact (congrArg Rat.cast (c.same.heap "3/unit" (by decide) _ _ _)).trans (old.1.unit l)

end FixedPoint.Online.Proof.Rational
