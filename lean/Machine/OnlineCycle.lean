import Machine.OnlineCharge

namespace FixedPoint.Online
variable {K W A M fuel : ℕ} {s : State}

/-- Run the binary expression generator to the next interaction. The
caller supplies fuel, not instructions, branch choices or answers. -/
def cycle (K W w : ℕ) : ℕ → State → Meter
  | 0,_ => ⟨.error,0,0,0⟩
  | n+1,s =>
    match machineStep K W w s with
    | .next t => toll K w s (cycle K W w n t)
    | v => toll K w s ⟨v,0,0,0⟩

def width (K W A : ℕ) := (base K W+1)*A
def roomCap (K A : ℕ) := 5+A+K+2

theorem cycle_ok (h : Stable K W s) (d : due K s.todo ≤ A)
    (p : s.mem.heap.length + due K s.todo + K + 2 ≤ M)
    (v : due K s.todo < fuel) :
    let z := cycle K W (width K W A) fuel s
    z.event = (seek K W s).1 ∧ Continues K W z.event ∧ Billed z (seek K W s).2 M := by
  induction fuel generalizing s with
  | zero => omega
  | succ n ih =>
    have u := h.limit
    have b : s.mem.heap.length + s.mem.reply.length + 2 ≤ M := by omega
    have g := preserve h
    have a := spend K W s
    dsimp only
    rw [cycle,width,generates h d,seek]
    cases e : step K W s with
    | next t =>
      rw [e,left] at a
      rw [e,Continues] at g
      have := active e
      have := heap_growth e
      obtain ⟨y,j,c⟩ := ih g (by omega) (by omega) (by omega)
      dsimp only
      rw [toll_event]
      exact ⟨y,j,bill_toll c b⟩
    | _ =>
      rw [e] at g
      dsimp only
      rw [toll_event]
      refine ⟨rfl,g,?_⟩
      have bp := @bill_toll K (width K W A) 0 M s
      simp only [add_zero] at bp
      exact bp (by simp [Billed]) b

end FixedPoint.Online
