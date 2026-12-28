import FixedPoint.OpDelivery

noncomputable section
namespace FixedPoint.Review
open Tariff One.Paper RatGame
variable {J : Type} [Fintype J] [Nonempty J] [DecidableEq J]

def Mode.transmit : Mode → Bool
  | .exact => false
  | .grid t => t

omit [DecidableEq J] in
theorem device_input (A : Problem J) (u : Mode) (x : J → ℝ) :
    let D := gameData A u
    let y := A.F₀ (Tariff.Finite.send D u.transmit x)
    D.O x = match u with
      | .exact => y
      | .grid _ => snap D.bits y := by
  cases u <;> rfl

omit [DecidableEq J] in
theorem signed_input (P : One.Input J) (u : Mode) (x : J → ℝ) :
    let y := P.F (Signed.sent P u x)
    Signed.reply P u x = match u with
      | .exact => y
      | .grid _ => snap (plan P).bits y := by
  cases u <;> rfl

end FixedPoint.Review
namespace FixedPoint.Tariff
open One One.Paper RatGame
variable {J : Type} [Fintype J] [Nonempty J]

def deviceCall (F : (J → ℝ) → J → ℝ) (u : Review.Mode) (bits : ℕ) (z : J → ℝ) : J → ℝ :=
  match u with
  | .exact => F z
  | .grid _ => snap bits (F z)

/-- Invoke the device on stored transmitted arguments, or the basic LP
solver on stored coefficients. The returned data receive fresh slots. -/
def Signed.handler (P : Input J) (u : Review.Mode) (L : BasicLP)
    (d : u = .exact → ∀ x, InCube x → (∀ j, x j ∈ Q) → ∀ j, P.F x j ∈ Q) :
    Handler (Signed.External P u L) := by
  intro R Q' n q l cmd ram
  cases cmd with
  | @query _ I inst x hx given =>
    let y := fun i => deviceCall P.F u (plan P).bits (fun j => ram.get (given i j))
    have same (i : I) : y i = Signed.reply P u (x i) := by
      simp only [y,Store.valid]
      cases u <;> rfl
    let values := fun i : I × J => y i.1 i.2
    have rat (i : I × J) : values i ∈ Q := by
      rw [show values i = Signed.reply P u (x i.1) i.2 from congrFun (same i.1) i.2]
      exact ((Signed.rational P u L d (.query x hx given) ram.rational).some i.1 i.2).down
    refine ⟨_,fun i => .inl i,ram.grow values rat,?_,_,_,_,le_rfl,le_rfl,le_rfl⟩
    exact fun i j => .inr ⟨(i,j),congrFun (same i) j⟩
  | @optimum _ I inst v c h rows cost =>
    let M := fun i j => ram.get (rows i j)
    let obj := fun i => ram.get (cost i)
    have mv : M = v := funext fun i => funext fun j => ram.valid (rows i j)
    have mc : obj = c := funext fun i => ram.valid (cost i)
    have feas : ∃ μ : Law I, ∀ j, μ.avg (fun i => M i j) = 0 := mv.symm ▸ h
    let y := (L.solve M obj feas).val.w
    have eq (w : I → J → ℝ) (g : I → ℝ)
        (a : ∃ μ : Law I, ∀ j, μ.avg (fun i => w i j) = 0) (e : w = v) (f : g = c) :
        (L.solve w g a).val.w = (L.solve v c h).val.w := by subst w;subst g;rfl
    have same : y = (L.solve v c h).val.w := eq M obj feas mv mc
    have rat (i : I) : y i ∈ Q :=
      L.always_preserves M obj feas (fun i j => by rw [mv];exact ram.rational (rows i j))
        (fun i => by rw [mc];exact ram.rational (cost i)) i
    refine ⟨_,fun i => .inl i,ram.grow y rat,?_,_,_,_,le_rfl,le_rfl,le_rfl⟩
    exact fun i => .inr ⟨i,congrFun same i⟩

def Finite.device (P : Problem J) (u : Review.Mode) (d : RationalData (Review.gameData P u)) :
    Handler (Finite.Query (Review.gameData P u) u.transmit) := by
  intro R Q' n q l cmd ram
  cases cmd with
  | point x hx logical known =>
    let D := Review.gameData P u
    let y := deviceCall P.F₀ u D.bits (fun j => ram.get (known j))
    have same : y = D.O x := by
      simp only [y,Store.valid]
      cases u <;> rfl
    have rat (i : J) : y i ∈ Q := by
      rw [same];exact d.reply x hx (fun j => ram.rational (logical j)) i
    refine ⟨_,fun i => .inl i,ram.grow y rat,?_,_,_,_,le_rfl,le_rfl,le_rfl⟩
    exact fun i => .inr ⟨i,congrFun same i⟩

end FixedPoint.Tariff
