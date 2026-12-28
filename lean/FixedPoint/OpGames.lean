import FixedPoint.OpSearch

noncomputable section
open Finset
namespace FixedPoint.Tariff.Finite

open EAH RatGame

variable {J I H M : Type} [Fintype J] [Fintype I] {P : Data J}

def target (x : Success P) (R : Ports) := ∀ j, x.val j ∈ₚ R

def send (P : Data J) (snap : Bool) (x : J → ℝ) :=
  if snap then One.Paper.snap P.bits x else x

/-- The reply device is invoked only after its input has been written. -/
inductive Query (P : Data J) (snap : Bool) : Service
  | point {R : Ports} (x : J → ℝ) (cube : InCube x) (logical : ∀ j, x j ∈ₚ R)
      (known : ∀ j, send P snap x j ∈ₚ R) :
      Query P snap R (fun S => ∀ j, P.O x j ∈ₚ S) (1+Fintype.card J) 1 0

variable {B : Box I} {U : Rows I M} {η : ℝ} {n : ℕ}

def record (U : Rows I M) (keep : M → Ports → Type) (a : M) (S : Ports) :=
  keep a S × U.c a ∈ₚ S × ∀ i, U.g a i ∈ₚ S

def result (keep : M → Ports → Type) (z : Certificate B U η n) (S : Ports) :=
  (∀ i, z.μ.w i ∈ₚ S) × ∀ i, record U keep (z.ms i) S

def responseData (U : Rows I M) (finish : H → Ports → Type) (keep : M → Ports → Type)
    (x : I → ℝ) (z : H ⊕ {m // U.u m x ≤ 0}) : Ports → Type :=
  Sum.elim finish (fun t => record U keep t.val) z

/-- A distribution service. The response is charged on every allowed
visit, including repeated requests. The caller must supply all endpoints,
tolerance, and a derivation of the full row and cached payload at an
arbitrary legal center. The service returns either a previously answered
terminal value or stored records with masses. It cannot request a fixed
point, a boundary certificate, a precomputed price or an uncharged row.
Internal service operations are outside the scalar count. -/
inductive Games (b : Size) (A : Service) (O : Engine) (e : Level) : Service
  | invoke {I M H : Type} [Fintype I] [Nonempty I] [DecidableEq I]
      {R : Ports} {B : Box I} {U : Rows I M} {η : ℝ} {q l f c d m k : ℕ}
      (valid : ∀ i, B.lo i ≤ B.hi i) (ger : Forward.Answer q l f c d m B U 0 H)
      (hd : Fintype.card I ≤ d) (hm : calls (Fintype.card I) η ≤ m)
      (hη : 0 < η) (hi : η ≤ 1) (box : ∀ i, -2 ≤ B.lo i ∧ B.hi i ≤ 2)
      (finish : H → Ports → Type) (keep : M → Ports → Type)
      (move : ∀ a S T, S ⊑ₚ T → keep a S → keep a T)
      (tol : η ∈ₚ R) (corners : ∀ i, B.lo i ∈ₚ R × B.hi i ∈ₚ R)
      (body : ∀ S, R ⊑ₚ S → ∀ x hx, (∀ i, x i ∈ₚ S) →
        Run b A S (b.H^k) q l (responseData U finish keep x (ger x hx).val)) :
      Games b A O e R (Sum.elim finish (result keep) (O.play e valid ger hd hm hη hi box).val)
        (calls (Fintype.card I) η*(b.H^k+1)) (calls (Fintype.card I) η*q)
        (calls (Fintype.card I) η*l+(1+calls (Fintype.card I) η))

def invoke {b : Size} {A : Service} {O : Engine} {e : Level} {R : Ports}
    {Z : Ports → Type} {k n q l : ℕ} (hn : n ≤ b.H)
    (h : Games b A O e R Z (n*(b.H^k+1)) q l) :
    Run b (Games b A O e) R (b.H^(k+2)) q l Z := by
  have u : n*(b.H^k+1) ≤ b.H^(k+2) := by
    rw [show k+2=k+1+1 from rfl,pow_succ' b.H (k+1)]
    exact Nat.mul_le_mul hn (by have := b.pad k;have := pow_pos b.pos k;omega)
  exact Run.pad (Run.call h (q:=0) (m:=0) (fun _ _ t => Run.done t)) u

end FixedPoint.Tariff.Finite
