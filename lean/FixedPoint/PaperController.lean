import FixedPoint.PaperPotential

noncomputable section
open Finset Real
namespace FixedPoint.One.Paper

variable {J : Type} [Fintype J] [Nonempty J] [DecidableEq J] {P : Input J}
  (L : BasicLP) (Y : Feed P)

def walkAt (w : J → Axis) :=
  homotopy (plan P) (transformed Y w) rfl Y.safe L

def play (w : J → Axis) :=
  trim (transformed Y w) (plan P) (walkAt L Y w) rfl Y.safe

def charge (w : J → Axis) := (walkAt L Y w).queries + Fintype.card (play L Y w).c.A

def perRound (P : Input J) := (plan P).K * poolLimit (Fintype.card J) + (Fintype.card J + 1)

theorem cost (w : J → Axis) : charge L Y w ≤ perRound P :=
  Nat.add_le_add (walkAt L Y w).bound (play L Y w).small

def check (w : J → Axis) (i : (play L Y w).c.A) :=
  let x := (play L Y w).x i
  dist₁ (Y.Y x) x ≤ P.τ₀ + 2*Y.e

instance (w : J → Axis) : DecidablePred (check L Y w) := fun _ =>
  by unfold check; infer_instance

/-- A trace records the actual homotopy and retained sample table at each round.
Each charge includes one evaluation per indexed candidate and per retained atom. -/
inductive Trace : (J → Axis) → ℕ → ℕ → (J → ℝ) → Prop where
  | done {w} (i) (h : check L Y w i) : Trace w 1 (charge L Y w) ((play L Y w).x i)
  | next {w n c x} (h : (play L Y w).missed)
      (rest : Trace (play L Y w).nextAxis n c x) : Trace w (n+1) (charge L Y w+c) x

structure Output (w : J → Axis) where
  n : ℕ
  q : ℕ
  x : J → ℝ
  trace : Trace L Y w n q x

def loop : (fuel t : ℕ) → (w : J → Axis) → Live P w t →
    t + fuel = rounds P → Output L Y w
  | 0, _, _, hist, time => False.elim (hist.time.ne (by simpa using time))
  | fuel+1,t,w,hist,time => by
    by_cases ok : ∃ i, check L Y w i
    · let i := Scan.first (check L Y w) ok
      exact ⟨1,charge L Y w,(play L Y w).x i.val,.done _ i.property⟩
    · have h : (play L Y w).missed := fun i => lt_of_not_ge fun e => ok ⟨i,e⟩
      let r := loop fuel (t+1) _ ((play L Y w).advance hist h) (by omega)
      exact ⟨r.n+1,charge L Y w+r.q,r.x,.next h r.trace⟩

def solve := loop L Y (rounds P) 0 _ (uniformLive P) (Nat.zero_add _)

theorem Trace.sound {w n q x} (r : Trace L Y w n q x) {t : ℕ} (l : Live P w t) :
    InCube x ∧ dist₁ (P.F x) x ≤ P.ε ∧ t+n ≤ rounds P ∧ q ≤ n*perRound P := by
  induction r generalizing t with
  | @done w i h =>
    exact ⟨(play L Y w).cube i,accept _ ((play L Y w).cube i) h,l.time,
      by rw [one_mul];exact cost L Y w⟩
  | @next w n q x h _ ih =>
    obtain ⟨c,r,f,g⟩ := ih ((play L Y w).advance l h)
    exact ⟨c,r,by omega,by rw [Nat.succ_mul,add_comm (charge L Y w)];exact Nat.add_le_add g (cost L Y w)⟩

theorem endpoint :
    let a := solve L Y
    InCube a.x ∧ dist₁ (P.F a.x) a.x ≤ P.ε ∧ a.n ≤ rounds P ∧
      a.n*(plan P).K ≤ rounds P*(plan P).K ∧ a.q ≤ rounds P*perRound P := by
  intro a
  obtain ⟨c,r,t,q⟩ := Trace.sound L Y a.trace (uniformLive P)
  simp only [zero_add] at t
  exact ⟨c,r,t,Nat.mul_le_mul_right _ t,q.trans (Nat.mul_le_mul_right _ t)⟩

end FixedPoint.One.Paper
