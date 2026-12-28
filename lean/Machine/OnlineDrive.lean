import Machine.OnlinePrograms

namespace FixedPoint.Online

/-- A family with a fixed polynomial cutoff for each choice of exponent.
Use the same cutoff for both guards. Input length counts the dimension
and reduced fraction words. -/
def inputSize (x : Input) :=
  x.d+x.p.num.natAbs.log2+x.p.den.log2+x.eps.num.natAbs.log2+x.eps.den.log2+11

def ceiling (x : Input) (k : ℕ) := inputSize x ^ (k+1)

theorem sized (x : Input) (k : ℕ) :
    x.inRange (ceiling x k) (ceiling x k) := by
  have u : inputSize x ≤ ceiling x k := by
    unfold ceiling;rw [pow_succ]
    exact Nat.le_mul_of_pos_left _ (pow_pos (by unfold inputSize;omega) _)
  simp only [Input.inRange,bitsOK,decide_eq_true_eq]
  unfold inputSize at u;omega

noncomputable def totalCost (k : ℕ) : Polynomial ℕ :=
  (poly solver).comp (Polynomial.X^(k+1))

theorem total_eq (x : Input) (k : ℕ) :
    (totalCost k).eval (inputSize x) = price (ceiling x k) solver := by
  rw [totalCost,Polynomial.eval_comp,Polynomial.eval_pow,Polynomial.eval_X,polynomial]
  rfl

/-- Only the external service sees the abstract backend state. It
receives the wire packet, never a supplied cursor or future answer. -/
abbrev Service (S : Type) := S → Request → List ℚ × S

inductive Exit where
  | answer (x : List ℚ)
  | stopped
  | fuel

variable {S : Type} {K W : ℕ} {x : Input} {u : Cursor} {F : (Fin x.d → ℝ) → Fin x.d → ℝ}

def drive (K W : ℕ) (x : Input) (o : Service S) : ℕ → Cursor → S → Cursor × Exit
  | 0,u,_ => (u,.fuel)
  | n+1,u,b =>
    match interact K W x u with
    | .answer y => (u,.answer y)
    | .stopped => (u,.stopped)
    | .request q t =>
      let z := o b q
      match replyTo K W u q t z.1 with
      | none => (u,.stopped)
      | some v => drive K W x o n v z.2

def run (x : Input) (k : ℕ) (o : Service S) (s : S) :=
  let N := ceiling x k
  drive N N x o (price N solver + 1) (initial N x) s

/-- Accepted map packets must implement the stated rounding operation.
A refused or oversized reply can stop execution. This contract grants
no control over arithmetic, control flow, LPs or the games. -/
def Honest (d : ℕ) (F : (Fin d → ℝ) → Fin d → ℝ) (o : Service S) :=
  ∀ b q, Check.Legit F (q,(o b q).1)

def Ended (K W : ℕ) (x : Input) (z : Cursor × Exit) :=
  z.2 ≠ .fuel ∧ ∀ y, z.2 = .answer y → interact K W x z.1 = .answer y

theorem drive_ok {o : Service S} (a : x.inRange K W) (h : Honest x.d F o)
    {n : ℕ} (b : S) (v : Play K W x F u) (g : budget K < n + u.past.length) :
    let z := drive K W x o n u b
    Play K W x F z.1 ∧ Ended K W x z := by
  induction n generalizing u b with
  | zero =>
    have c := (controller a v).2.2.1
    omega
  | succ n ih =>
    rw [drive]
    cases e : interact K W x u with
    | stopped => exact ⟨v,by simp [Ended]⟩
    | answer y => exact ⟨v,by simp [Ended,e]⟩
    | request q t =>
      dsimp only
      cases m : replyTo K W u q t (o b q).1 with
      | none => exact ⟨v,by simp [Ended]⟩
      | some w =>
        refine ih _ (.extend v e m (h b q)) ?_
        unfold replyTo at m
        cases b' : respond K W t (o b q).1 with
        | none => simp [b'] at m
        | some s =>
          simp [b'] at m
          subst w
          simp only [List.length_cons]
          omega

theorem running {o : Service S} (h : Honest x.d F o) (k : ℕ) (b : S) :
    let N := ceiling x k
    let z := run x k o b
    Play N N x F z.1 ∧ Ended N N x z ∧ Costs N N x z.1 := by
  let N := ceiling x k
  have u := sized x k
  obtain ⟨y,e⟩ := drive_ok u h (n:=price N solver+1) b .beginAt
    (by rw [budget,polynomial];change price N solver < price N solver+1+0;omega)
  exact ⟨y,e,controller u y⟩

end FixedPoint.Online
