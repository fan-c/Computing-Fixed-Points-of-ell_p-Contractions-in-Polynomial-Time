import Machine.FnCells

noncomputable section
namespace FixedPoint.Online.Proof.Rational
open Bits Cells Selection RatGame
variable {S : Type} {p : Env S} {a v u : Point S} {m n i j k w : ℕ}
  {b : Tariff.Size} {D : Band b} {x y r₀ : ℝ}

open Design
variable {J : Type} [Fintype J] [Nonempty J] {X : Data J} {B : Band (Tariff.Finite.capacity X)}
local instance (s : String) : Decidable (Init.legalName s) := by unfold Init.legalName;infer_instance
local instance (d s : String) : Decidable (Init.other d s) := by unfold Init.other;infer_instance

open Slices
variable {u₀ : Profile} {st : FixedPoint.State J} {d : J}

variable {t : (Design.scale X).Mark} {q : ℕ}

variable {m₀ : u₀.Models st d}

def arrays := ["1/med","2/mark","2/fine","2/tag"] ++ prices
def partitionKeys := "j" :: (knotKeys ++ work ++ markScratch)

structure Table (X : Data J) (m : u₀.Models st d) (j : ℕ) (v : Point S) : Prop where
  med : (cell v "1/med" j 0:ℝ) = Scale.median m
  mark : ∀ t, (cell v "2/mark" j ((Design.scale X).markNumber t):ℝ) = (Design.scale X).mark m t
  fine : ∀ i : (Design.scale X).Edge, (cell v "2/fine" j i.val:ℝ) = (Design.scale X).edge m i
  tags : ∀ i : (Design.scale X).Edge, cell v "2/tag" j i.val = tagAt (Design.scale X) m i
  values : ∀ t, CellData X m j t v

theorem Table.copy (g : Table X m₀ j a)
    (keep : ∀ s ∈ arrays, ∀ k, (s = "1/med" → k = 0) → cell v s j k = cell a s j k) : Table X m₀ j v :=
  ⟨by rw [keep _ (by decide) _ (by simp),g.med],fun t => by rw [keep _ (by decide) _ (by simp),g.mark],
    fun t => by rw [keep _ (by decide) _ (by simp),g.fine],fun t => by rw [keep _ (by decide) _ (by simp),g.tags],
    fun t => (g.values t).carry (fun s e => keep _ (List.mem_append_right _ e) _ (by
      intro eq;subst s;contradiction))⟩

structure BuiltAxis (X : Data J) (m : u₀.Models st d) (j : ℕ) (a v : Point S) : Prop where
  same : Same a v partitionKeys
  keep : ∀ s ∈ arrays, ∀ l k, l ≠ j → (s = "1/med" → k = 0) → cell v s l k = cell a s l k
  table : Table X m j v

def partitionBody := block [Finite.axisKnots,Finite.coarseCells,Finite.labels]

set_option maxHeartbeats 1800000 in
theorem partitionAxis (h : Budget p X B) (g : Measured X u₀ (B.W 0)) (m : u₀.Models st d)
    (rdy : Current p X u₀ j a) :
    ∃ v, Runs p partitionBody a v ∧ BuiltAxis X m j a v := by
  obtain ⟨u,knots,f⟩ := axisKnots h g m rdy
  obtain ⟨v,run,c⟩ := cellsRun h g (rdy.carry f.same (by decide)) f.labels f.median
  have ready := copyLabels (X:=X) f.labels c.same (by decide)
  have fit := Tariff.Finite.fits X
  obtain ⟨y,s,z,keep,tags⟩ := Selection.labels ready (fit.edges.trans h.fuel)
    (fit.marks.trans h.fuel) (fit.marks.trans h.digit)
  have all : Same a y partitionKeys :=
    ((f.same.more (ys:=partitionKeys) (by decide)).trans (c.same.more (by decide))).trans
      (z.more (by decide))
  refine ⟨y,knots.cons (run.cons (s.cons .skip)),all,?_,
    ⟨?_,?_,?_,tags,fun t => (c.done t (markPos t)).carry
      (fun k e => z.cell k ((by decide : ∀ k ∈ prices, k ∉ markScratch) k e) _ _)⟩⟩
  · intro key e l k ne single
    change key ∈ ["1/med","2/mark","2/fine","2/tag","2/upper","2/cap","2/penalty","2/mean"] at e
    simp only [List.mem_cons,List.not_mem_nil,or_false] at e
    rcases e with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · rw [single rfl,z.cell _ (by decide),c.same.cell _ (by decide),f.medOthers _ ne]
    · rw [z.cell _ (by decide),c.same.cell _ (by decide),f.markOthers _ _ ne]
    · rw [z.cell _ (by decide),c.same.cell _ (by decide),f.fineOthers _ _ ne]
    · rw [keep _ _ ne,c.same.cell _ (by decide),f.same.cell _ (by decide)]
    all_goals rw [z.cell _ (by decide),c.keep _ (by decide) _ _ ne,f.same.cell _ (by decide)]
  · rw [z.cell _ (by decide),c.same.cell _ (by decide),f.median]
  · intro t;rw [z.cell _ (by decide),ready.values]
  · intro i;rw [z.cell _ (by decide),ready.edge]

end FixedPoint.Online.Proof.Rational
