import FixedPoint.BandUpdate
import FixedPoint.Work

/-! Refinement of the denotational evaluator by compressed band histories.
The two rounding indices can be computed in time linear in the exponent. -/
noncomputable section
namespace FixedPoint.One.Bands

/-- Read the next digit after doubling. The separate x = 1 case ensures
the rightmost dyadic point is represented, also at precision zero. -/
def digits (x : ℝ) : ℕ → ℕ
  | 0 => if 1 ≤ x then 1 else 0
  | n+1 =>
    let k := 2 * digits x n
    if (k:ℝ)+1 ≤ (2:ℝ)^(n+1)*x then k+1 else k

theorem digits_bounds {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) (n : ℕ) :
    (digits x n:ℝ) ≤ (2:ℝ)^n*x ∧ (2:ℝ)^n*x < (digits x n:ℝ)+1 := by
  induction n with
  | zero =>
    rw [digits]
    split <;> norm_num <;> constructor <;> linarith [hx.1,hx.2]
  | succ n ih =>
    rw [digits]
    split <;> simp only [Nat.cast_succ,Nat.cast_mul,Nat.cast_zero,pow_succ] at * <;>
      constructor <;> linarith

theorem digits_floor {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) (n : ℕ) :
    digits x n = ⌊(2:ℝ)^n*x⌋₊ := by
  obtain ⟨a,b⟩ := digits_bounds hx n
  apply le_antisymm (Nat.le_floor a)
  have h := Nat.floor_le (mul_nonneg (pow_nonneg (by norm_num : (0:ℝ) ≤ 2) n) hx.1)
  have u := h.trans_lt b
  rw [← Nat.cast_succ] at u
  exact Nat.le_of_lt_succ (Nat.cast_lt.mp u)

theorem digits_ceil {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) (n : ℕ) :
    ⌈(2:ℝ)^n*x⌉₊ =
    (if (2:ℝ)^n*x ≤ digits x n then digits x n else digits x n+1) := by
  obtain ⟨a,b⟩ := digits_bounds hx n
  have h : digits x n ≤ ⌈(2:ℝ)^n*x⌉₊ := Nat.cast_le.mp (a.trans (Nat.le_ceil _))
  split
  · exact le_antisymm (Nat.ceil_le.mpr (by assumption)) h
  · next e =>
    refine le_antisymm (Nat.ceil_le.mpr ?_) (Nat.succ_le_of_lt (lt_of_not_ge ?_))
    · rw [Nat.cast_succ];exact b.le
    · exact fun f => e (Nat.ceil_le.mp f)

variable {J : Type} [Fintype J] [Nonempty J] [DecidableEq J]
  {P : Input J} {p : J → Law (Fin P.mesh)} {t : ℕ}

structure Memory (P : Input J) (p : J → Law (Fin P.mesh)) (t : ℕ) where
  es : J → List Band
  size : ∀ j, (es j).length = t
  models : ∀ j, Models (p j) (es j)

namespace Memory

def start (P : Input J) : Memory P (fun _ => uniform P.mesh) 0 :=
  ⟨fun _ => [],fun _ => rfl,fun _ => initial _⟩

variable (s : Memory P p t)

def read (u : J → ℝ) (j : J) := inverse (s.es j) (1/2) (1/2) (u j)

omit [Nonempty J] [DecidableEq J] in
theorem read_eq {u : J → ℝ} (hu : InCube u) : s.read u = physical p u :=
  funext fun j => (s.models j).read (hu j)

def update (b : Round P.discounted p P.τ₀) : Memory P b.update (t+1) where
  es j := push P.mesh (s.es j) (s.read (b.c.z (b.l j)) j) (s.read (b.c.z (b.r j)) j)
  size j := by simp [push,s.size]
  models j := by
    rw [s.read_eq (b.spec.cube (b.l j)),s.read_eq (b.spec.cube (b.r j))]
    exact (s.models j).update b j

def query (a : Evaluator P) (η : ℝ) (z : J → ℝ) :=
  let u := clip z
  let x := s.read u
  let y := a.value η x
  roundTo (bits (Fintype.card J) η) (clip (fun j => u j + (y j-x j)/2))

omit [Nonempty J] [DecidableEq J] in
theorem query_eq (a : Evaluator P) (η : ℝ) :
    s.query a η = a.query p η := by
  funext z
  simp only [query,s.read_eq (clipped z),Evaluator.query]
  rfl

def oracle (a : Evaluator P) :
    Oracle (transformed P.discounted p) (P.settings p).h P.δ := by
  let exactO := a.oracle p (P.settings p).pos P.delta.1
  exact {exactO with
    eval := s.query a P.precision
    cube := by rw [s.query_eq]; exact exactO.cube
    error := by rw [s.query_eq]; exact exactO.error}

omit [DecidableEq J] in
theorem oracle_eq (a : Evaluator P) :
    s.oracle a = a.oracle p (P.settings p).pos P.delta.1 := by
  have ext {G : Map J} {h δ : ℝ} (o r : Oracle G h δ)
      (e : o.eval = r.eval) (v : o.ν = r.ν) : o = r := by
    cases o;cases r;cases e;cases v;rfl
  exact ext _ _ (s.query_eq a P.precision) rfl

end Memory
end FixedPoint.One.Bands
