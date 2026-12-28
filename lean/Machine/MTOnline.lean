import Machine.MTParse

namespace FixedPoint.Binary

open Online
variable {K : ℕ} {s t : Online.State} {m : Mem} {f : Online.Frame} {ts : List Online.Frame}
    {q : Request} {x : Input}

variable {r y : List ℚ}

variable {k e n : ℕ} {S : Type} {o : Service S} {b : S} {u : Cursor}


/-- Exact online semantics. A nonhalting state executes the unique
table entry on the four scanned cells. A port transition is possible
only with a complete tagged packet. It invokes the current service
once and cannot choose the response or the next service state.
The log and the count are outputs of the rules. -/
inductive Operates (M : Machine) (o : Service S) :
    Option M.Q → Tapes → S → Tapes → Log → ℕ → Prop
  | stop (t b) : Operates M o none t b t [] 0
  | advance {p t b w j z l n} (h : M.step p (read t) = (.move w,j))
      (tail : Operates M o j (moveAll w t) b z l n) :
      Operates M o (some p) t b z l (1+n)
  | wire {p t b q j z l n} (h : M.step p (read t) = (.wire,j))
      (ready : t.b = showTape (code q))
      (tail : Operates M o j {t with b := showTape (code (o b q).1)} (o b q).2 z l n) :
      Operates M o (some p) t b z (exchange (q,(o b q).1)::l) n

variable {M : Machine} {p : Option M.Q} {v z : Tapes} {l : Log}

theorem Path.online {q : Option M.Q} (path : Path M p v q z l n) (endEq : q = none)
    (serves : Served o b l) : ∃ j ≤ n, Operates M o p v b z l j := by
  induction path generalizing b with
  | done =>
    subst_vars
    exact ⟨0,le_rfl,.stop _ _⟩
  | up _ le ih =>
    obtain ⟨j,h,t⟩ := ih endEq serves
    exact ⟨j,h.trans le,t⟩
  | more h a _ ih =>
    cases a with
    | localStep =>
      obtain ⟨j,g,t⟩ := ih endEq serves
      exact ⟨_,Nat.add_le_add_left g 1,.advance h t⟩
    | port e =>
      simp only [List.singleton_append] at *
      cases serves with
      | more u =>
        obtain ⟨j,g,t⟩ := ih endEq u
        exact ⟨_,g.trans (Nat.le_add_left _ _),.wire h e t⟩

theorem Operates.deterministic (a : Operates M o p v b z l n)
    {z' : Tapes} {l' : Log} {n' : ℕ} (d : Operates M o p v b z' l' n') :
    z = z' ∧ l = l' ∧ n = n' := by
  induction a generalizing z' l' n' with
  | stop => cases d;exact ⟨rfl,rfl,rfl⟩
  | advance h _ ih =>
    cases d with
    | advance g t =>
      rw [h] at g
      cases g
      obtain ⟨rfl,rfl,rfl⟩ := ih t
      exact ⟨rfl,rfl,rfl⟩
    | wire g => rw [h] at g;cases g
  | wire h e _ ih =>
    cases d with
    | advance g => rw [h] at g;cases g
    | wire g f t =>
      rw [h] at g
      cases g
      have q := code_injective (show_injective (e.symm.trans f))
      cases q
      obtain ⟨rfl,rfl,rfl⟩ := ih t
      exact ⟨rfl,rfl,rfl⟩

def OnlineRun (M : Machine) (o : Service S) (b : S) (x : Input)
    (y : List ℚ) (l : List Check.Exchange) (n : ℕ) :=
  Operates M o (some M.start) (image (fresh (code x))) b (image (fresh (code y))) (chronology l) n

end FixedPoint.Binary
