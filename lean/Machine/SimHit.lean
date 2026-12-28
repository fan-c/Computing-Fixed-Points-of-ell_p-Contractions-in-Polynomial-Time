import Machine.SimFilter

noncomputable section
namespace FixedPoint.Online.Proof.Walk
open One.Paper Bits.Signed Cells Check
open Signed (x)
variable {S : Type} {p : Env S} [NeZero p.x.d] {P : One.Input (Fin p.x.d)}
  {w : Fin p.x.d → Raw} {a u v : Point S} {i m : ℕ} {g : Bundle (p:=p) P w}
  {order : Ranks a m g.c.A}

def resetScreen : List C := [set "hit" 0,set "kept" 0,
  times "j" (r "d") (block [put "lo" (r "j") 1,put "hi" (r "j") 0])]
def cutoffTest := le (r "cutoff") (Signed.mass (r "a"))
def computeNorm : List C := [set "norm" 0,
    times "j" (r "d") (block [
      inc "norm" (mag ((1-(r "gamma"))*ans (r "j")-x (r "a") (r "j"))),
      put "lo" (r "j") (lo (at₁ "lo" (r "j")) (x (r "a") (r "j"))),
      put "hi" (r "j") (hi (at₁ "hi" (r "j")) (x (r "a") (r "j")))])]
def passes := le (r "norm") (r "eps"/2+2*r "d"/r "grid")
def chooseTest := both (eq (r "hit") 0) passes
def chooseRow := onlyIf chooseTest (block [set "hit" 1,set "winner" (r "a")])
def visitOld := onlyIf cutoffTest (block
  ([inc "kept" 1,Signed.physical (r "a") "old"] ++ computeNorm ++ [chooseRow]))

def Database (u : Point S) (i : ℕ) (l : List ℚ) :=
  ∀ k, k < l.length → cell u "2/x" i k = part l k

structure HistoryAt (order : Ranks a m g.c.A) (i : ℕ) (u : Point S) : Prop where
  count : num u "kept" = order.total i
  hit : num u "hit" = 0 ∨ num u "hit" = 1
  detects : ∀ k, order.position k < i → goodAt (p:=p) g k → num u "hit" = 1
  proof : num u "hit" = 1 →
    ∃ k, order.position k < i ∧ goodAt (p:=p) g k ∧
      num u "winner" = order.position k ∧
      ∃ y q, y.length = p.x.d ∧ vector p.x.d y = g.x k ∧
        Database u (order.position k) y ∧ q ∈ u.past ∧
        matchesAt (plan P).bits p.x.d p.x.snap y q

theorem HistoryAt.seen (h : HistoryAt (p:=p) order m u) (d : num u "d" = p.x.d) :
    Seen (p:=p) g u := by
  refine ⟨d,by rw [reg,h.count,order.last],fun k => h.detects k (order.bound k),?_⟩
  intro ok
  obtain ⟨k,_,pass,pos,y,q,l,pt,data,mem,msg⟩ := h.proof ok
  exact ⟨k,pass,_,y,q,l,pt,⟨pos,data⟩,mem,msg⟩

theorem HistoryAt.drop (h : HistoryAt (p:=p) order i u) (hi : i < m)
    (miss : ¬ accepted a i) : HistoryAt (p:=p) order (i+1) (u.set "a" i) := by
  have hn (k) : order.position k ≠ i := fun e => miss ((order.exact i hi).mpr ⟨k,e⟩)
  refine ⟨by rw [order.stay i hi miss];exact h.count,h.hit,?_,?_⟩
  · intro k hk
    exact h.detects k (by have := hn k;omega)
  intro ok
  obtain ⟨k,pos,pass,b,y,q,l,pt,data,mem,msg⟩ := h.proof ok
  exact ⟨k,Nat.lt_succ_of_lt pos,pass,b,y,q,l,pt,data,mem,msg⟩

/-- State of a single norm and extrema pass before testing the score. -/
structure Updated (u v : Point S) (i : ℕ) (ys : List ℚ) : Prop where
  count : num v "kept" = num u "kept"+1
  same : num v "hit" = num u "hit"
  winner : num v "winner" = num u "winner"
  row : num v "a" = i
  saved : Database v i ys
  older : ∀ j, j < i → ∀ y, Database u j y → Database v j y

def record (v : Point S) (i : ℕ) := (v.set "hit" 1).set "winner" i

omit [NeZero p.x.d] in
theorem choose (h : num v "hit" = 0) (yes : val v.mem passes = 1)
    (index : num v "a" = i) (room : i ≤ p.W) :
    Runs p chooseRow v (record v i) := by
  apply ifYes
  · change (if (if num v "hit" = 0 then (1:ℚ) else 0) = 1 ∧ val v.mem passes = 1 then (1:ℚ) else 0) = _
    simp [h,yes]
  exact .cons (.set rfl (fit_one _)) (.cons (.set
    (show val (v.set "hit" 1).mem (r "a") = i from index) (fit_nat (p:=p) room)) .skip)

omit [NeZero p.x.d] in
theorem passBy (h : num v "hit" = 1 ∨ val v.mem passes ≠ 1) :
    Runs p chooseRow v v := by
  apply ifNo
  change (if (if num v "hit" = 0 then (1:ℚ) else 0) = 1 ∧ val v.mem passes = 1 then (1:ℚ) else 0) ≠ _
  rcases h with t|t <;> simp [t]

end FixedPoint.Online.Proof.Walk
