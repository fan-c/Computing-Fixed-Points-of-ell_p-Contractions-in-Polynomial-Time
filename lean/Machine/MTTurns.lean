import Machine.MTDevice

namespace FixedPoint.Binary

open Online
variable {K : ℕ} {s t : Online.State} {m : Mem} {f : Online.Frame} {ts : List Online.Frame}
    {q : Request} {x : Input}

variable {r y : List ℚ}

variable {k e n : ℕ} {S : Type} {o : Service S} {b : S} {u : Cursor}


/-- Chronological service consistency, starting with no supplied answer. -/
inductive Served (o : Service S) : S → Log → Prop
  | halt (b) : Served o b []
  | more {b q l} (tail : Served o (o b q).2 l) :
      Served o b (exchange (q,(o b q).1) :: l)

def chronology (l : List Check.Exchange) := l.reverse.map exchange
def observe (p : Cursor × Online.Exit) := (p.1.past,p.2)

theorem internal_turn (p : step K K u.current = .next t) (n : ℕ) (x : Input)
    (o : Service S) (b : S) : observe (drive K K x o n u b) =
      observe (drive K K x o n ⟨t,u.past⟩ b) := by
  have e : interact K K x u = interact K K x ⟨t,u.past⟩ := by
    unfold interact
    rw [seek,p]
    dsimp only
    cases (seek K K t).1 <;> rfl
  cases n with
  | zero => rfl
  | succ n =>
    simp only [drive,e]
    cases interact K K x ⟨t,u.past⟩ with
    | answer => rfl
    | stopped => rfl
    | request q v =>
      have l : replyTo K K u q v (o b q).1 =
          replyTo K K ⟨t,u.past⟩ q v (o b q).1 := rfl
      dsimp only
      rw [l]
      cases replyTo K K ⟨t,u.past⟩ q v (o b q).1 <;> rfl

theorem port_turn (p : step K K u.current = .ask q t)
    {w : Cursor} (a : replyTo K K u q t (o b q).1 = some w) (n : ℕ) (x : Input) :
    drive K K x o (n+1) u b = drive K K x o n w (o b q).2 := by
  rw [drive]
  have l : interact K K x u = .request q t := by unfold interact;rw [seek,p];rfl
  simp only [l,a]

theorem last_turn (p : step K K u.current = .result y) (h : Enabled K K x u)
    (n : ℕ) (o : Service S) (b : S) :
    audit x u.past y = true ∧ drive K K x o (n+1) u b = (u,.answer y) := by
  have t := live_step h
  rw [p,Live] at t
  refine ⟨t,?_⟩
  have l : interact K K x u = .answer y := by
    unfold interact
    rw [seek,p]
    simp only [expose,t,if_true]
  rw [drive,l]

theorem reply_parts {w : Cursor} (a : replyTo K K u q t r = some w) :
    respond K K t r = some w.current ∧ w.past = (q,r)::u.past := by
  unfold replyTo at a
  cases g : respond K K t r with
  | none => simp [g] at a
  | some t =>
    simp [g] at a
    subst w
    exact ⟨rfl,rfl⟩

theorem due_pos (p : step K K s ≠ .error) : 0 < due K s.todo := by
  rcases s with ⟨_|⟨f,l⟩,m⟩
  · contradiction
  have e := frame_count K (f::l)
  exact lt_of_lt_of_le (Nat.succ_pos _) e

theorem pays {r d i j : ℕ} (h : i < j) :
    1 + (turnCost r d - 1) + (i*turnCost r d + 1) ≤ j*turnCost r d + 1 := by
  have g := Nat.mul_le_mul_right (turnCost r d) h
  rw [Nat.succ_mul] at g
  have v : 0 < turnCost r d := by unfold turnCost;omega
  omega

end FixedPoint.Binary
