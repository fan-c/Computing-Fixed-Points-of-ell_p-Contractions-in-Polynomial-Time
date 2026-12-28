import Machine.NumNorm

noncomputable section
namespace FixedPoint.Online.Proof.Walk
open One One.Paper Bits.Signed Tariff.Signed.Tape Cells Selection Bits Finset Check
variable {S : Type} {p : Env S} [NeZero p.x.d] {P : One.Input (Fin p.x.d)}
  {w : Fin p.x.d → Raw} {a v : Point S} {t level : ℕ}

variable {u : Point S} {i m : ℕ} {g : Bundle (p:=p) P w} {order : Ranks a m g.c.A}
  {k : g.c.A}

def filteredKeys := ["1/mass","2/old"] ++ headKeys

structure Filtered (p : Env S) [NeZero p.x.d] {P : One.Input (Fin p.x.d)}
    {w : Fin p.x.d → Raw} (g : Bundle (p:=p) P w)
    {m : ℕ} {a : Point S} (order : Ranks a m g.c.A) (i : ℕ) (v : Point S) : Prop where
  frame : ∀ l ∈ filteredKeys, ∀ j k, cell v l j k = cell a l j k
  range : RangeAt (p:=p) g order i v

theorem Filtered.head (f : Filtered p g order i u) (h : Header p P t w a) :
    Header p P t w u := h.carry (fun _ hl => f.frame _ (List.mem_append_right _ hl))

theorem Filtered.transport (f : Filtered p g order i u)
    (z : ∀ l ∈ ["1/lo","1/hi"] ++ filteredKeys, ∀ j k, cell v l j k = cell u l j k) :
    Filtered p g order i v :=
  ⟨fun l hl j k => (z l (List.mem_append_right _ hl) j k).trans (f.frame l hl j k),
    f.range.carry (fun l hl j => z l (List.mem_append_left _ hl) j 0)⟩

def scanning (g : Bundle (p:=p) P w) (order : Ranks a m g.c.A) (i : ℕ) (heap : Heap) :=
  ∀ u : Point S, u.mem.heap = heap → Filtered p g order i u

theorem Filtered.store (f : Filtered p g order i u) : scanning (p:=p) g order i u.mem.heap :=
  fun _ h => f.transport (fun _ _ _ _ => by unfold cell;rw [h])

structure Extremes (v : Point S) (g : Bundle (p:=p) P w) : Prop where
  points : ∀ j : Fin p.x.d, (lower v j.val:ℝ) = (g.box j).l ∧ (upper v j.val:ℝ) = (g.box j).r

def boxed (p : Env S) [NeZero p.x.d] (P : One.Input (Fin p.x.d))
    (t : ℕ) (w : Fin p.x.d → Raw) (g : Bundle (p:=p) P w) (heap : Heap) :=
  ∀ v : Point S, v.mem.heap = heap → Header p P t w v ∧ Extremes (p:=p) v g

theorem scanMath (size : Fits (p:=p) P level) (eps : (p.x.eps:ℝ) = P.ε)
    (stock : Stock P w t) (head : Header p P t w a) (len : num a "size" = m)
    (order : Ranks a m g.c.A)
    (points : ∀ k (j : Fin p.x.d), (Cells.old a (order.position k) j.val:ℝ)*(plan P).h =
      g.c.z k j) :
    Nonempty (ScanMath (p:=p) (g:=g) order (boxed p P t w g)) := by
  refine ⟨⟨scanning (p:=p) g order,?_,?_,?_,?_,?_⟩⟩
  · obtain ⟨v,run,same,h,c,r⟩ := initEdges (Nat.le_of_succ_le size.dims.1) head.dim
    have f : Filtered p g order 0 v := by
      refine ⟨fun l hl => same.cell l
        ((by decide : ∀ l ∈ filteredKeys, l ∉ initKeys) l hl),?_⟩
      intro j
      rw [(r j).1,(r j).2]
      exact Encloses.zero _ _ _
    exact ⟨v,run,f.store,(same.num "size" (by decide)).trans len,h,c⟩
  · intro i _ u pre
    have f := pre u rfl
    exact ⟨f.frame "cutoff" (by decide) _ _,f.frame "1/mass" (by decide) _ _⟩
  · intro i lt u pre no
    have f := pre u rfl
    have d : Filtered p g order (i+1) u := ⟨f.frame,fun j => (f.range j).drop lt no⟩
    have z : Same u (u.set "a" i) ["a"] := (Same.refl _).set (by decide) _
    exact (d.transport (v:=u.set "a" i) (fun l hl => z.cell l
      ((by decide : ∀ l ∈ ["1/lo","1/hi"] ++ filteredKeys, l ∉ ["a"]) l hl))).store
  · intro i _ u st _ k pos
    have f := st u rfl
    have step : Same u (plusOne u i) ["a","kept"] :=
      ((Same.refl _).set (s:="a") (by decide) _).set (by decide) _
    have old (j : Fin p.x.d) : (cell (plusOne u i) ("2/"++"old") i j.val:ℝ)*(plan P).h =
        g.c.z k j := by
      rw [step.cell _ (by decide),f.frame _ (by decide),← pos]
      exact points _ _
    obtain ⟨v,xs,run,msg,db,fr⟩ := site (row:="a") (name:="old")
      size stock ((f.head head).frame step (by decide)) (g.grid k) (by decide) (by decide)
      (show num (plusOne u i) "a" = i from rfl) old
    refine ⟨v,xs,run,fr.same.past,msg,?_⟩
    intro b eq reply
    have heap (l : String) (j k : ℕ) : cell b l j k = cell v l j k := by
      unfold cell;rw [eq]
    have hold (l : String) (hl : l ∉ siteKeys) (j k : ℕ) :
        cell b l j k = cell (plusOne u i) l j k :=
      (heap l _ _).trans (fr.same.cell l hl _ _)
    have clean : ∀ l ∈ ["1/lo","1/hi"] ++ filteredKeys,
        l ∉ siteKeys ∧ l ∉ ["a","kept"] := by decide
    have prior : Filtered p g order i b := f.transport fun l hl j k =>
      (hold l (clean l hl).1 j k).trans (step.cell _ (clean l hl).2 _ _)
    have ix : num b "a" = i := hold "a" (by decide) 0 0
    have loc (j : Fin p.x.d) : (cell b "2/x" i j.val:ℝ) = g.x k j := by
      rw [heap];exact (fr.points j j.isLt).1
    obtain ⟨o,proof,same,limits,norm⟩ := computeExtrema size eps stock (prior.head head)
      prior.range pos ix loc reply
    have done : Filtered p g order (i+1) o :=
      ⟨fun l hl j k => (same.cell l ((by decide : ∀ l ∈ filteredKeys, l ∉ normKeys) l hl)
        j k).trans (prior.frame l hl j k),limits⟩
    have h := done.head head
    have win : Same o (Walk.record o i) ["hit","winner"] :=
      ((Same.refl _).set (s:="hit") (by decide) _).set (by decide) _
    have other := done.transport (v:=Walk.record o i) (fun l hl => win.cell l
      ((by decide : ∀ l ∈ ["1/lo","1/hi"] ++ filteredKeys, l ∉ ["hit","winner"]) l hl))
    refine ⟨o,proof,same.past,⟨?_,?_,?_,?_,?_,?_⟩,h.dim,h.accuracy,h.grid,norm,done.store,other.store⟩
    · exact (same.num "kept" (by decide)).trans (hold "kept" (by decide) _ _)
    · exact (same.num "hit" (by decide)).trans (hold "hit" (by decide) _ _)
    · exact (same.num "winner" (by decide)).trans (hold "winner" (by decide) _ _)
    · exact (same.num "a" (by decide)).trans ix
    · intro j hj
      rw [same.cell _ (by decide),heap];exact db _ hj
    · intro l hl y old j hj
      rw [same.cell _ (by decide),heap,fr.other _ hl.ne]
      exact old _ hj
  · intro v last
    refine ⟨((last v rfl).head head).dim,?_⟩
    intro u eq
    have f := last u eq
    exact ⟨f.head head,⟨fun j => (f.range j).endpoints⟩⟩

end FixedPoint.Online.Proof.Walk
