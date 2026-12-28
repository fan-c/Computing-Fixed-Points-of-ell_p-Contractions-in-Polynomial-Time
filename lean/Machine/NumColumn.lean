import Machine.NumStage

noncomputable section
namespace FixedPoint.Online.Proof.Walk
open One One.Paper Bits.Signed Tariff.Signed.Tape Cells Selection Bits Finset
variable {S : Type} {p : Env S} [NeZero p.x.d] {P : One.Input (Fin p.x.d)}
  {w : Fin p.x.d → Raw} {a v : Point S} {t level : ℕ}

variable {n : ℕ} {s : Layer (p:=p) P w n}
  {ord : s.c.A ≃ Fin (Fintype.card s.c.A)} {j : Sign (Fin p.x.d)}

open Check
variable {k : ℕ} {i : CloudStep.Atoms s}

structure NewPrice (a : Point S) (s : Layer (p:=p) P w n)
    (i : CloudStep.Atoms s) (k : ℕ) : Prop where
  row : RowAt (p:=p) a s i k
  cost : (Cells.price a k:ℝ) = (plan P).prices s.c i
  fit : bitsOK p.W (Cells.price a k)
  coord : num a "moveCoord" = i.1.1.val
  dir : num a "direction" = (face i.1.2).val

theorem NewPrice.transfer (h : NewPrice (p:=p) a s i k)
    (g : ∀ l ∈ ["2/candidate","1/cost","moveCoord","direction"], ∀ i j, cell v l i j = cell a l i j) :
    NewPrice (p:=p) v s i k := by
  have e : Cells.price v k = Cells.price a k := g _ (by decide) _ _
  refine ⟨?_,e.symm ▸ h.cost,e.symm ▸ h.fit,
    (g "moveCoord" (by decide) 0 0).trans h.coord,(g "direction" (by decide) 0 0).trans h.dir⟩
  intro j
  unfold cand
  rw [g _ (by decide)]
  exact h.row j

theorem priced (size : Fits (p:=p) P level) (eps : (p.x.eps:ℝ) = P.ε)
    (stock : Stock P w t) (hn : n < (plan P).K)
    (pre : Stage (p:=p) a t s ord k) (coord : num a "moveCoord" = i.1.1.val)
    (dir : num a "direction" = (face i.1.2).val) (src : num a "source" = (ord i.2).val) :
    ∃ y, Front p [moveRows,Signed.tangent] a y ∧
      Stage (p:=p) y t s ord k ∧ NewPrice (p:=p) y s i k := by
  obtain ⟨v,run,fr,row,rows⟩ := shift size hn pre.base.head pre.base.prior pre.base.col coord dir src
  have h := pre.base.carry fr (by decide)
  obtain ⟨y,cost,f,hc,ok,fees⟩ := tangent size eps stock hn h.head h.den h.col row
  have fresh : NewPrice (p:=p) y s i k := by
    refine ⟨row.frame f (by decide),hc,ok,?_,?_⟩
    · rw [f.num _ (by decide),fr.num _ (by decide),coord]
    · rw [f.num _ (by decide),fr.num _ (by decide),dir]
  refine ⟨y,.cons run (.cons cost .nil),⟨h.carry f (by decide),?_⟩,fresh⟩
  intro l hl
  apply (pre.done _ hl).transfer
  · intro j
    exact (f.cell "2/candidate" (by decide) _ _).trans (rows _ hl.ne j)
  · exact (fees _ hl.ne).trans (fr.cell "1/cost" (by decide) _ _)
  · intro j
    exact (f.cell "2/balance" (by decide) _ j).trans (fr.cell _ (by decide) _ _)

theorem commit (size : Fits (p:=p) P level) (eps : (p.x.eps:ℝ) = P.ε)
    (stock : Stock P w t) (hn : n < (plan P).K)
    (pre : Stage (p:=p) a t s ord k) (fresh : NewPrice (p:=p) a s i k)
    (idx : (serial (p:=p) s ord i).val = k)
    (loc : ∀ j : Fin p.x.d, (cell a "2/x" k j.val:ℝ) =
      physical (mode w) (One.pool (plan P).h s.c i) j)
    (reply : vector p.x.d a.mem.reply =
      (device P p.x.snap).O (physical (mode w) (One.pool (plan P).h s.c i))) :
    ∃ o, Front p afterMove a o ∧ current p t s ord (k+1) o.mem.heap ∧
      num o "moveCoord" = i.1.1.val ∧ num o "direction" = (face i.1.2).val := by
  obtain ⟨v,run,f,values,old⟩ := balRow size eps stock hn pre.base.head pre.base.col
    fresh.row pre.base.time loc reply
  have h := pre.base.carry f (by decide)
  have cap : k+1 ≤ p.W := by
    rw [← idx]
    exact (serial (p:=p) s ord i).isLt.trans_le ((atomLimit s).trans size.limits.2)
  let o := v.set "col" (k+1:ℕ)
  have incCol : Runs p (inc "col" 1) v o := by
    refine Runs.set ?_ (fit_nat (p:=p) cap)
    change num v "col"+1 = _
    rw [h.col,Nat.cast_succ]
  have g : Same v o ["col"] := (Same.refl _).set (by decide) _
  have base : Foundation (p:=p) o t s ord (k+1) :=
    ⟨h.head.frame g (by decide),h.prior.frame g (by decide),h.den.frame g (by decide),h.time,rfl⟩
  have next : Stage (p:=p) o t s ord (k+1) := by
    refine ⟨base,?_⟩
    intro l hl
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ hl) with eq|lt
    · have e := (serial (p:=p) s ord).injective (Fin.ext (eq.trans idx.symm))
      subst l
      rw [idx]
      have now := fresh.transfer (v:=v) (fun s hs => f.cell s
        ((by decide : ∀ s ∈ ["2/candidate","1/cost","moveCoord","direction"], s ∉ balKeys) s hs))
      exact ⟨now.row.frame g (by decide),now.cost,now.fit,values⟩
    exact (pre.done _ lt).transfer (fun j => f.cell "2/candidate" (by decide) _ j)
      (f.cell "1/cost" (by decide) _ _) (old _ lt.ne)
  refine ⟨o,.cons run (.cons incCol .nil),next.store,?_,?_⟩
  · rw [g.num _ (by decide),f.num _ (by decide),fresh.coord]
  · rw [g.num _ (by decide),f.num _ (by decide),fresh.dir]

theorem column (size : Fits (p:=p) P level) (eps : (p.x.eps:ℝ) = P.ε)
    (stock : Stock P w t) (hn : n < (plan P).K)
    (pre : Stage (p:=p) a t s ord k) (coord : num a "moveCoord" = i.1.1.val)
    (dir : num a "direction" = (face i.1.2).val) (src : num a "source" = (ord i.2).val)
    (idx : (serial (p:=p) s ord i).val = k) :
    ∃ y v xs, let z := physical (mode w) (One.pool (plan P).h s.c i)
      Front p [moveRows,Signed.tangent] a y ∧
      Front p (makeSite (r "col") "candidate") y v ∧ Site p P z v xs ∧
      ∀ b : Point S, b.mem.heap = v.mem.heap →
        vector p.x.d b.mem.reply = (device P p.x.snap).O z →
        ∃ o, Front p afterMove b o ∧ current p t s ord (k+1) o.mem.heap ∧
          num o "moveCoord" = i.1.1.val ∧ num o "direction" = (face i.1.2).val := by
  obtain ⟨y,first,h,g⟩ := priced size eps stock hn pre coord dir src
  obtain ⟨v,xs,send,msg,_,table⟩ := site (row:="col") (name:="candidate") size stock
    h.base.head ((plan P).moved_lattice (s.grid i.2) i.1) (by decide) (by decide)
    h.base.col g.row
  refine ⟨y,v,xs,first,send,msg,?_⟩
  intro b heap rep
  have same : ∀ l, l ∉ siteKeys → ∀ j h, cell b l j h = cell y l j h := by
    intro l hl j u
    rw [show cell b l j u = cell v l j u by unfold cell;rw [heap]]
    exact table.same.cell _ hl _ _
  have f := h.transfer (v:=b) (fun l hl => same l
    ((by decide : ∀ l ∈ stageKeys, l ∉ siteKeys) l hl))
  have q := g.transfer (v:=b) (fun l hl => same l
    ((by decide : ∀ l ∈ ["2/candidate","1/cost","moveCoord","direction"], l ∉ siteKeys) l hl))
  apply commit size eps stock hn f q idx _ rep
  intro j
  rw [show cell b "2/x" k j.val = cell v "2/x" k j.val by unfold cell;rw [heap]]
  exact (table.points j j.isLt).1

end FixedPoint.Online.Proof.Walk
