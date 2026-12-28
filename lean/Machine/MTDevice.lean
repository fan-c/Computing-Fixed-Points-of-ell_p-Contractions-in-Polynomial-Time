import Machine.MTPacket

namespace FixedPoint.Binary

open Online
variable {K : ℕ} {s t : Online.State} {m : Mem} {f : Online.Frame} {ts : List Online.Frame}
    {q : Request} {x : Input}

variable {r y : List ℚ}

variable {k e n : ℕ} {S : Type} {o : Service S} {b : S} {u : Cursor}


structure Device (k : ℕ) where
  init : Cmd
  body : Cmd
  a : ℕ
  d : ℕ
  boot : ∀ x, Go init (fresh (code x)) (liveTape x (start (ceiling x k) solver x))
    ((mass x+2)^a+2)
  eval : ∀ x s, Listed s → alive k x s →
    Go body (liveTape x s) (eventTape x (step (ceiling x k) (ceiling x k) s))
      (2+((encoded x s).size+2)^d)

theorem device_exists (k : ℕ) : Nonempty (Device k) := by
  obtain ⟨c,a,h⟩ := (boot_code k).code.limit
  obtain ⟨p,d,l⟩ := (dispatch_code k).code.limit
  refine ⟨⟨c ;;ₜ push true,pop ;;ₜ p,a,d,?_,?_⟩⟩
  · intro x
    have r := h x []
    rw [List.append_nil,List.append_nil] at r
    exact r.thenRun (Go.pushBit _ true)
  · intro x s ok good
    have r := l ⟨(x,s),ok,good⟩ []
    rw [List.append_nil,List.append_nil] at r
    exact (Go.popBit true _).thenRun r

def Device.cycle (D : Device k) := D.body ;;ₜ react
def Device.loop (D : Device k) := Cmd.loop test D.cycle
def Device.program (D : Device k) := D.init ;;ₜ D.loop ;;ₜ pop
def turnCost (r d : ℕ) := (buffer r+2)^d + 16*buffer r + 32
def cost (r a d : ℕ) := (8*r+2)^a + r*turnCost r d + 6

variable (D : Device k)

theorem Device.internal (h : Room (ceiling x k) s)
    (p : step (ceiling x k) (ceiling x k) s = .next t) :
    Go D.cycle (liveTape x s) (liveTape x t) (turnCost (arena (ceiling x k)) D.d - 1) := by
  have g := D.eval x s h.listed (by unfold alive;rw [p];simp)
  rw [p] at g
  have := Nat.pow_le_pow_left (Nat.add_le_add_right h.bits 2) D.d
  exact (g.thenRun (react_next _ _)).up (by unfold turnCost;omega)

theorem Device.terminal (h : Room (ceiling x k) s)
    (p : step (ceiling x k) (ceiling x k) s = .result y) :
    Go D.cycle (liveTape x s) (finalTape y) (turnCost (arena (ceiling x k)) D.d - 1) := by
  have g := D.eval x s h.listed (by unfold alive;rw [p];simp)
  rw [p] at g
  have := Nat.pow_le_pow_left (Nat.add_le_add_right h.bits 2) D.d
  exact (g.thenRun (react_result _ _)).up (by unfold turnCost;omega)

theorem Device.call (h : Room (ceiling x k) s)
    (p : step (ceiling x k) (ceiling x k) s = .ask q t)
    {w : Online.State} (a : respond (ceiling x k) (ceiling x k) t r = some w) :
    Exec D.cycle (liveTape x s) (liveTape x w) [exchange (q,r)]
      (turnCost (arena (ceiling x k)) D.d - 1) := by
  have g := D.eval x s h.listed (by unfold alive;rw [p];simp)
  rw [p] at g
  have := Nat.pow_le_pow_left (Nat.add_le_add_right h.bits 2) D.d
  have b := Proof.step_data h.sound
  rw [p,Proof.WireData] at b
  have := request_le (q:=q) b
  have v := (h.ask p a).1.replyRoom
  apply Exec.up (Exec.seq g (react_ask x q a))
  unfold respond at a
  split at a
  · cases a
    change mass r ≤ _ at v
    unfold turnCost buffer at *
    omega
  contradiction

end FixedPoint.Binary
