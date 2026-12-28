import Machine.SimCalls

noncomputable section
namespace FixedPoint.Online.Proof.Games
open RatGame EAH Dialog
variable {J : Type} [Fintype J] [Nonempty J] [DecidableEq J] {P : Data J}
  {s : Scale (P.p-1) P.z} {b : FixedPoint.State J} (w : View b)

/-- Orders are physical register layouts, shared by encoding and decoding. -/
structure Board (s : Scale (P.p-1) P.z) where
  size : Tariff.Size
  D : Bits.Band size
  fits : Tariff.Finite.Fits size s
  innerOrder : Fin (Inner.dim s.shape) ≃ Inner.Key s.shape
  outerOrder : Fin (View.dim s) ≃ View.Key s

variable (B : Board s) (k : J → Fin s.N)
abbrev inside (s : Scale (P.p-1) P.z) (w : View b) := fun j => s.inside (w.valid j)
abbrev fineRows (s : Scale (P.p-1) P.z) (w : View b) (k : J → Fin s.N) :=
  Inner.rows s.shape (w.v s) (inside s w) (View.cube s k) (w.proper s k)

def fine : Game where
  side := .inner
  b := B.size
  D := B.D
  I := Inner.Key s.shape
  order := B.innerOrder
  M := Inner.Sample s.shape (w.v s) (inside s w) (View.cube s k) (w.proper s k)
  B := Inner.B s.shape
  U := fineRows s w k
  fee := P.fee
  dim := B.fits.fine
  steps := B.fits.inside
  valid _ := by norm_num [Inner.B]
  slack := ⟨P.fp,P.fs⟩
  nonempty := inferInstance

def coarse : Game where
  side := .outer
  b := B.size
  D := B.D
  I := View.Key s
  order := B.outerOrder
  M := w.Move s
  B := w.box s
  U := w.rows s
  fee := P.fee
  dim := B.fits.coarse
  steps := B.fits.outside
  valid i := w.limits s i.1 i.2
  slack := ⟨P.fp,P.fs⟩
  nonempty := inferInstance

abbrev cellAt (s : Scale (P.p-1) P.z) (w : View b) (k : J → Fin s.N) :=
  cell (w.v s) (inside s w) (View.cube s k) (w.proper s k)
def sites (s : Scale (P.p-1) P.z) (w : View b) (k : J → Fin s.N)
    (q : Inner.Key s.shape → ℝ) :=
  fun j => (s.shape.respondI (cellAt s w k j) (fun i => q (j,i))).val
def point (s : Scale (P.p-1) P.z) (w : View b) (k : J → Fin s.N)
    (q : Inner.Key s.shape → ℝ) :=
  Inner.point s.shape (w.v s) (inside s w) (View.cube s k) (w.proper s k) (sites s w k q)

def sample (q : Inner.Key s.shape → ℝ) (miss : ¬ P.test (point s w k q)) :
    (fine w B k).M :=
  let x := point s w k q
  ⟨sites s w k q,x,P.residual x,
    Inner.gradient s.shape (w.v s) (inside s w) (View.cube s k) (w.proper s k)
      (sites s w k q) x (P.residual x),rfl,rfl,miss,rfl⟩

omit [DecidableEq J] [Nonempty J] in
theorem cube (q : Inner.Key s.shape → ℝ) : InCube (point s w k q) :=
  Inner.cube _ _ _ _ _ _

omit [DecidableEq J] in
theorem fineGER (q : Inner.Key s.shape → ℝ) (miss : ¬ P.test (point s w k q)) :
    (fine w B k).U.u (sample w B k q miss) q ≤ 0 := by
  let I := View.cube s k
  let x := point s w k q
  change (fineRows s w k).u _ _ ≤ 0
  rw [Inner.readout]
  apply le_trans _ (show (Fintype.card J:ℝ)*0 ≤ 0 by simp)
  apply I.response (w.v s) (w.proper s k) (g := P.residual x) (P.unit (cube w k q)) le_rfl
  intro j
  rcases (s.shape.respondI (cellAt s w k j) (fun i => q (j,i))).property with h|h|h
  · exact Or.inl h
  · exact Or.inr (.inl h)
  · exact Or.inr (.inr (abs_nonpos_iff.mpr h))

def boundary (z : (fine w B k).Cert) : w.Witness s k :=
  Inner.extract s.shape (w.v s) (inside s w) (View.cube s k) (w.proper s k) z

def crosses (q : View.Key s → ℝ) :=
  ∀ y : w.Witness s k, ∃ l,
    pairing y.c (w.table s q l) + 8*FixedPoint.D y.c (w.mean s) ≤ 0

omit [Nonempty J] in
theorem coarseGER (q : View.Key s → ℝ) (y : w.Witness s k) (l : Hyp J)
    (cross : crosses w k q)
    (best : ∀ i, pairing y.c (w.table s q l) ≤ pairing y.c (w.table s q i)) :
    (w.rows s).u ⟨l,k,y⟩ q ≤ 0 := by
  obtain ⟨i,h⟩ := cross y
  rw [View.utility]
  exact (add_le_add (best i) le_rfl).trans h

end FixedPoint.Online.Proof.Games
