import Machine.RSPorts
import Machine.SimResults

noncomputable section
namespace FixedPoint.ServiceBridge
open Finset
open Online Online.Check Online.Proof Online.Proof.Dialog PolyOracle.LP

variable (L : Solver) (q : Query) (k : ℕ) (x : Input)

theorem paused (G : Game) (s : Saved → Prop) :
    Games.WhilePaused (configured k x (service L q)) (nested G s) := by
  rintro ms z ⟨a,b⟩ h n l _ _
  exact h

/-- The session contract is implemented for arbitrary register orders,
with a fresh top level and a single suspended outer game. -/
def backend [NeZero x.d] (P : Problem (Fin x.d)) (level : ℕ)
    (ord : Games.Orders (RatGame.rounded P x.snap)) :
    Games.Backend (configured k x (service L q)) P level ord := by
  intro n z
  let B := Games.board (configured k x (service L q)) P level ord
  let C := Games.coarse z.view B
  let D := Games.fine z.view B
  exact {
    top := top C
    nested := fun ms y i => nested (D i) (Link C ms y)
    reset := fun _ => trivial
    legal := top_ok L q (G:=C) rfl
    pause := fun _ _ _ _ => Iff.rfl
    inner := fun ms y i => nested_ok L q (G:=D i) (Link C ms y) rfl
    keep := fun ms y i => paused L q k x (D i) (Link C ms y)
  }

end FixedPoint.ServiceBridge
