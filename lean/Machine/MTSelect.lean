import Machine.MTLabels

namespace FixedPoint.Binary

open Online
variable {I : Type} {u : I → Tree} {a b : I → ℕ} {m : I → Mem} {x y : I → Key}
  {h : I → Heap} {z : I → List ℚ}

variable {f : I → Online.Frame} {t : I → List Online.Frame} {v : I → Input}


theorem Has.frame (p : Has u f) :
    Has u (fun i => (indexOf (label (f i)),counters (f i))) := p.code

theorem Has.loopFrame (s : String) (g : E) (body : C) (p : Has u a) (q : Has u b) :
    Has u (fun i => Online.Frame.iter s (a i) (b i) g body) :=
  ((Has.const _ (indexOf (.back s g body))).pair (p.pair q)).code

theorem Has.vacuous {A : Type} [Form A] {z : I → A} (h : ∀ _ : I, False) : Has u z :=
  ⟨nop,_,.const _ 0,fun i => (h i).elim⟩

/-- A finite chain of tests. The number of tests depends only on the
controller, independently of the input and of the oracle. -/
theorem Has.select {A : Type} [Form A] {z : I → A}
    (p : Has u f) (ok : ∀ i, label (f i) ∈ table)
    (one : ∀ r ∈ table, ∀ {J : Type} (g : J → I), (∀ i, label (f (g i)) = r) →
      Has (fun i => u (g i)) (fun i => z (g i))) : Has u z := by
  have aux (l : List Label) (sub : ∀ r ∈ l, r ∈ table) {J : Type} (g : J → I)
      (hit : ∀ i, label (f (g i)) ∈ l) :
      Has (fun i => u (g i)) (fun i => z (g i)) := by
    induction l generalizing J with
    | nil => exact Has.vacuous fun i => List.not_mem_nil (hit i)
    | cons r l ih =>
      have k := sub r List.mem_cons_self
      let cond (j : J) := decide (indexOf (label (f (g j))) = indexOf r)
      apply ((p.frame.fst.reindex g).eq (.const _ (indexOf r))).branch
      · exact one r k (J:={j // cond j = true}) (fun i => g i.val)
          fun i => index_unique (ok _) k (of_decide_eq_true i.property)
      · refine ih (fun y hy => sub y (.tail _ hy)) (J:={j // cond j = false}) (fun i => g i.val) fun i => ?_
        rcases List.mem_cons.mp (hit i.val) with eq|h
        · exact False.elim (of_decide_eq_false i.property (congrArg indexOf eq))
        exact h
  exact aux table (fun _ h => h) id ok

def portId : Port → ℕ
  | .map => 0
  | .basic => 1
  | .coarseOpen => 2
  | .fineOpen => 3
  | .coarseRow => 4
  | .fineRow => 5
instance : Form Request := ⟨fun r => form (portId r.port,r.data)⟩

/-- The reply is the first field, so the service can insert it by
prefixing its serialized answer to the suspended state. -/
def saved (x : Input) (s : Online.State) := (x,s.todo,s.mem.heap)
def runningState (x : Input) (s : Online.State) := (s.mem.reply,saved x s)
def encoded (x : Input) (s : Online.State) := form (runningState x s)

def eventCode (x : Input) : Event → Tree
  | .next s => .fork (form true) (encoded x s)
  | .ask q t => .fork (.fork (form true) (form q)) (form (saved x t))
  | .result y => .fork .tip (form y)
  | .error => .tip

end FixedPoint.Binary
