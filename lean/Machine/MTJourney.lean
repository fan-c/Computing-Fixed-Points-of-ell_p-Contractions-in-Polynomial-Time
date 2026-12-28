import Machine.MTTurns

namespace FixedPoint.Binary

open Online
variable {K : ℕ} {s t : Online.State} {m : Mem} {f : Online.Frame} {ts : List Online.Frame}
    {q : Request} {x : Input}

variable {r y : List ℚ}

variable {k e n : ℕ} {S : Type} {o : Service S} {b : S} {u : Cursor}


variable {b₀ : S} (D : Device k)

/-- At a reachable finish, compile away the redundant recheck.
The exit header is exactly its rejection bit. This equality is derived
from the controller invariant, including the check of a past exchange. -/
theorem Device.diagnostic (sim : Simulation (ceiling x k) (ceiling x k) x o b₀)
    (v : sim.inv u b) (h : Room (ceiling x k) u.current)
    (p : step (ceiling x k) (ceiling x k) u.current = .result y) :
    Go D.cycle (liveTape x u.current) (fresh ((!audit x u.past y) :: code y))
      (turnCost (arena (ceiling x k)) D.d - 1) := by
  rw [(last_turn p (sim.ready v) 0 o b).1]
  exact D.terminal h p

def Journey (D : Device k) (x : Input) (o : Service S) (b : S) (u : Cursor)
    (z : List Check.Exchange × Online.Exit) :=
  ∃ y l, z.2 = .answer y ∧ chronology z.1 = chronology u.past ++ l ∧ Served o b l ∧
    Exec D.loop (liveTape x u.current) (finalTape y) l
      (due (ceiling x k) u.current.todo * turnCost (arena (ceiling x k)) D.d + 1)

/-- Simultaneous induction for internal and external transitions.
There is no trace input, look-ahead or assumption that drive terminates successfully. -/
theorem Device.journey (sim : Simulation (ceiling x k) (ceiling x k) x o b₀)
    (v : sim.inv u b) (h : Room (ceiling x k) u.current)
    (fuel : due (ceiling x k) u.current.todo < n) :
    Journey D x o b u (observe (drive (ceiling x k) (ceiling x k) x o n u b)) := by
  let K := ceiling x k
  generalize g : due (ceiling x k) u.current.todo = m
  induction m using Nat.strong_induction_on generalizing u b n with
  | h m ih =>
    cases n with
    | zero => omega
    | succ n =>
      cases p : step (ceiling x k) (ceiling x k) u.current with
      | error =>
        have a := live_step (sim.ready v)
        rw [p,Live] at a
        contradiction
      | next t =>
        obtain ⟨r,f⟩ := h.next p
        have w := sim.internal v p
        have a : due K t.todo < n+1 := f.trans fuel
        obtain ⟨y,l,e,z,j,d⟩ := ih _ (f.trans_eq g) w r a rfl
        rw [internal_turn p]
        refine ⟨y,l,e,z,j,?_⟩
        exact (Exec.tick (p:=test) rfl (D.internal h p) d).up (pays f)
      | ask q t =>
        obtain ⟨w,a,z⟩ := sim.external v p
        obtain ⟨r,tape⟩ := reply_parts a
        obtain ⟨room,f⟩ := h.ask p r
        have g₁ : due K w.current.todo < n := Nat.lt_of_lt_of_le f (Nat.le_of_lt_succ fuel)
        obtain ⟨y,l,e,c,j,d⟩ := ih _ (f.trans_eq g) z room g₁ rfl
        rw [port_turn p a]
        refine ⟨y,exchange (q,(o b q).1)::l,e,?_,.more j,?_⟩
        · rw [c,tape]
          simp [chronology]
        exact (Exec.tick (p:=test) rfl (D.call h p r) d).up (pays f)
      | result y =>
        obtain ⟨ok,e⟩ := last_turn p (sim.ready v) n o b
        rw [e]
        refine ⟨y,[],rfl,(List.append_nil _).symm,.halt b,?_⟩
        have t := D.diagnostic sim v h p
        rw [ok] at t
        have l : Go D.loop (finalTape y) (finalTape y) 1 := Exec.done rfl
        have a : 0 < due (ceiling x k) u.current.todo := due_pos (K:=K) (by rw [p];simp)
        have r := pays (r:=arena K) (d:=D.d) a
        rw [Nat.zero_mul] at r
        exact (Exec.tick (p:=test) rfl t l).up r

end FixedPoint.Binary
