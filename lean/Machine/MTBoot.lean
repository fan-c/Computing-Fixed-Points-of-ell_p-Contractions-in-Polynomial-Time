import Machine.MTDispatch

namespace FixedPoint.Binary

open Online
variable {K : ℕ} {s t : Online.State} {m : Mem} {f : Online.Frame} {ts : List Online.Frame}
    {q : Request} {x : Input}


/-- The program computes K from the actual binary fields, once. -/
theorem boot_code (k : ℕ) : Has (fun x : Input => form x)
    (fun x => encoded x (start (ceiling x k) solver x)) := by
  have H := Has.ident (fun x : Input => x)
  have z := H.snap.qFlag
  have a := ((Has.const _ (⟨"snap",0,0,0⟩ : Key)).pair z).cons (.const _ [])
  have b := ((Has.const _ (⟨"eps",0,0,0⟩ : Key)).pair H.tol).cons a
  have c := ((Has.const _ (⟨"p",0,0,0⟩ : Key)).pair H.param).cons b
  have d := ((Has.const _ (⟨"d",0,0,0⟩ : Key)).pair H.dim.qCast).cons c
  have e := ((Has.const _ (⟨"limit",0,0,0⟩ : Key)).pair (H.cap k).qCast).cons d
  exact H.state (.const _ [Online.Frame.exec solver]) (e.newMem (.const _ []))

def alive (k : ℕ) (x : Input) (s : Online.State) := step (ceiling x k) (ceiling x k) s ≠ .error
def Listed (s : Online.State) := ∀ f ∈ s.todo, label f ∈ table
abbrev Active (k : ℕ) := {r : Input × Online.State // Listed r.2 ∧ alive k r.1 r.2}

theorem dispatch_code (k : ℕ) : Has (fun z : Active k => encoded z.val.1 z.val.2)
    (fun z => eventCode z.val.1 (step (ceiling z.val.1 k) (ceiling z.val.1 k) z.val.2)) := by
  have H := Has.ident (fun z : Active k => runningState z.val.1 z.val.2)
  exact Has.step (w:=fun z : Active k => z.val.2) k H.snd.fst H.snd.snd.fst
    (H.snd.snd.snd.newMem H.fst) (fun z => z.property.1) (fun z => z.property.2)

def after (P : Online.State → Prop) : Event → Prop
  | .next s | .ask _ s => P s
  | _ => True

theorem listed_step (h : Listed s) : after Listed (step K K s) := by
  rcases s with ⟨_|⟨f,fs⟩,m⟩
  · trivial
  have t : ∀ f ∈ fs, label f ∈ table := fun _ hf => h _ (.tail _ hf)
  have a := chart_closed solver (label f) (h f List.mem_cons_self)
  cases f with
  | exec c =>
    cases c <;> simp only [step,dispatch] <;> (try split) <;>
      simp only [after,Listed,List.forall_mem_cons] <;>
      first | trivial | exact t | skip
    all_goals
      simp only [jumps,label,List.mem_cons,List.not_mem_nil,or_false] at a
      first
      | exact ⟨a _ (Or.inl rfl),a _ (Or.inr rfl),t⟩
      | exact ⟨a _ rfl,t⟩
      | exact ⟨a _ (by simp [label]),t⟩
  | iter name i n g b =>
    cases n with
    | zero => exact t
    | succ n =>
      simp only [step,dispatch]
      split
      · exact List.forall_mem_cons.mpr ⟨a _ (by simp [label,jumps]),
          List.forall_mem_cons.mpr ⟨a _ (by simp [label,jumps]),t⟩⟩
      exact t

end FixedPoint.Binary
