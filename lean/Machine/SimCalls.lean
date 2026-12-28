import Machine.SimDialog

namespace FixedPoint.Online.Proof.Dialog
open Check
variable {S : Type} {p : Env S} {G : Game} {A : Memory G S} {a b : Point S}
  {d : ℕ} {F : (Fin d → ℝ) → Fin d → ℝ} {e : E}
  {R : Records G S} {l : List ℚ} {m : G.M} {x : G.I → ℝ} {ms : List G.M}

structure Wire (a : Point S) (e : E) (l : List ℚ) : Prop where
  count : ⌊val a.mem e⌋₊ = l.length
  wire : data a.mem l.length = l

/-- The numerical record relation ignores the reply buffer and the
service state. Only the explicit register heap is retained. -/
def Local (R : Records G S) :=
  ∀ {ms a b}, R ms a → a.mem.heap = b.mem.heap → R ms b

theorem launch (cap : Capacity p G) (law : Lawful p.o A) (honest : Honest d F p.o)
    (idle : A.idle a.backend) (hist : Good F a) (op : Opening G l) (w : Wire a e l)
    (frame : Local R) (init : R [] (a.set G.side.stored 0))
    (limit : val a.mem (r "limit") = p.K) :
    let b := a.atCall p ⟨G.side.opening,l⟩
    Runs p (.call G.side.opening e) a b ∧ R [] (b.set G.side.stored 0) ∧ Good F b ∧
    Reply A [] b.mem.reply b.backend ∧ val b.mem (r "limit") = p.K := by
  have h := law.openBox idle op
  have size : l.length ≤ p.K := by
    rw [op.len]
    exact (Nat.add_le_add_left (Nat.mul_le_mul_left 2 G.dim) 2).trans
      ((messages G.b).2.trans cap.wire)
  have c := h.bounded cap
  have run := Runs.call (p:=p) (a:=a) (port:=G.side.opening) w.count size w.wire c.1 c.2
  exact ⟨run,frame init rfl,run.good honest hist,h,limit⟩

theorem submit (cap : Capacity p G) (law : Lawful p.o A) (honest : Honest d F p.o)
    (paused : A.waiting ms x a.backend) (hist : Good F a) (row : Cut G x m l) (w : Wire a e l)
    (frame : Local R) (save : R (ms++[m]) a) :
    let b := a.atCall p ⟨G.side.turn,l⟩
    Runs p (.call G.side.turn e) a b ∧ R (ms++[m]) b ∧ Good F b ∧
      Reply A (ms++[m]) b.mem.reply b.backend := by
  have h := law.sendRow paused row
  have size : l.length ≤ p.K := by
    have dim : G.n ≤ G.b.H := G.dim
    have high := (messages G.b).2.trans cap.wire
    rw [row.len];omega
  have c := h.bounded cap
  have run := Runs.call (p:=p) (a:=a) (port:=G.side.turn) w.count size w.wire c.1 c.2
  exact ⟨run,frame save rfl,run.good honest hist,h⟩

theorem respond {pre : List C} {t : List Frame} (cap : Capacity p G) (law : Lawful p.o A)
    (honest : Honest d F p.o) (paused : A.waiting ms x a.backend) (hist : Good F a)
    (work : Front p pre a b) (same : b.backend = a.backend)
    (row : Cut G x m l) (w : Wire b e l) (frame : Local R) (save : R (ms++[m]) b)
    (next : ∀ m u, R (ms++[m]) u → Good F u → Reply A (ms++[m]) u.mem.reply u.backend →
      Safe p t u) :
    Safe p (.exec (block (pre++[.call G.side.turn e]))::t) a := by
  rw [← same] at paused
  obtain ⟨go,r,k,y⟩ := submit cap law honest paused (work.good honest hist) row w frame save
  exact .pre work (.firstRun go (.skip (next _ _ r k y)))

end FixedPoint.Online.Proof.Dialog
