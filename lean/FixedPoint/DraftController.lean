import FixedPoint.DraftUpdate

/-! The finite-p controller. Its changing data consist only of the
piecewise density profiles. The reference subdivision and its potential
occur in the invariant, never in a loop over intervals. -/
noncomputable section
open Finset Real
namespace FixedPoint.Draft
open EAH View
variable {J : Type} [Fintype J] [Nonempty J] [DecidableEq J]
  {P : Problem J} {s : Scale (P.p-1) P.ζ}

def Live (P : Problem J) (n : ℕ) (b : State J) :=
  ∀ a, InCube a → P.F a = a → 1 < rexp ((n:ℝ)*gain)*b.potential a P.ρ

structure Bank (s : Scale (P.p-1) P.ζ) (n : ℕ) where
  axis : J → Profile
  size : ∀ j, (axis j).marks.card ≤ (P.budget-n)*(3*(s.N+1)+1)
  valid : ∃ b, Live P n b ∧ ∀ j, (axis j).Models b j

namespace Bank

variable {n : ℕ}

def start (s : Scale (P.p-1) P.ζ) : Bank s P.budget where
  axis _ := Profile.initial
  size _ := by simp [Profile.initial]
  valid := by
    refine ⟨P.start,fun a ha _ => ?_,(Store.start P).models⟩
    exact (budget_exhausted _ P.rho_pos).trans_le
      (mul_le_mul_of_nonneg_left (P.warm ha) (Real.exp_pos _).le)

def view (a : Bank s n) : View a.valid.choose := ⟨a.axis,a.valid.choose_spec.2⟩

theorem impossible (a : Bank s 0) : False := by
  obtain ⟨x,hx,fix⟩ := P.fixed_point
  obtain ⟨b,h,_⟩ := a.valid
  have u := h x hx fix
  simp only [Nat.cast_zero,zero_mul,Real.exp_zero,one_mul] at u
  exact u.not_ge (mass_le b.w _)

def advance (a : Bank s (n+1)) (hn : n+1 ≤ P.budget) (cost : Budget s)
    (t : a.view.Ticket s) : Bank s n where
  axis := t.push
  size j := by
    have h := (t.push_size j).trans (Nat.add_le_add (a.size j) le_rfl)
    rw [show P.budget-n = P.budget-(n+1)+1 by omega,Nat.succ_mul]
    exact h
  valid := by
    obtain ⟨d,h⟩ := a.view.align s
    refine ⟨t.after d,fun x hx fix => ?_,t.model h⟩
    have old := a.valid.choose_spec.1 x hx fix
    rw [Nat.cast_succ,add_mul,one_mul,Real.exp_add,mul_assoc] at old
    exact old.trans_le (mul_le_mul_of_nonneg_left (t.progress cost h hx fix) (Real.exp_pos _).le)

end Bank

namespace Drive
variable (s : Scale (P.p-1) P.ζ)
def queries := steps s * Inner.steps s.shape
def programs := steps s*(1+Inner.steps s.shape)+(1+steps s)
def D := max (Inner.dim s.shape) (dim s)
def M := max (Inner.steps s.shape) (steps s)
def cols := pairVariables (D s) (M s)
def rows := pairConstraints (D s) (M s)

abbrev Result (n : ℕ) :=
  Paid (n*queries s) (n*programs s) (n*queries s) (n*steps s) (D s) (M s) (Success P)

variable (small : Budget s) (enough : Enough s) (O : Oracle)

def loop : (n : ℕ) → n ≤ P.budget → Bank s n → Result s n
  | 0, _, a => a.impossible.elim
  | n+1, hn, a => by
    let run := a.view.play s enough O
    rcases run.val with hit|z
    · refine ⟨hit,run.log,?_,?_,?_,?_,run.sized⟩
      · rw [Nat.succ_mul];exact run.q_ok.trans (Nat.le_add_left _ _)
      · rw [Nat.succ_mul];exact run.l_ok.trans (Nat.le_add_left _ _)
      · rw [Nat.succ_mul];exact run.f_ok.trans (Nat.le_add_left _ _)
      · rw [Nat.succ_mul];exact run.c_ok.trans (Nat.le_add_left _ _)
    let tail := loop n (by omega) (a.advance hn small (a.view.select s z))
    refine ⟨tail.val,.seq run.log tail.log,?_,?_,?_,?_,⟨run.sized,tail.sized⟩⟩
    · rw [Nat.succ_mul,Nat.add_comm (n*_)]; exact Nat.add_le_add run.q_ok tail.q_ok
    · rw [Nat.succ_mul,Nat.add_comm (n*_)]; exact Nat.add_le_add run.l_ok tail.l_ok
    · rw [Nat.succ_mul,Nat.add_comm (n*_)]; exact Nat.add_le_add run.f_ok tail.f_ok
    · rw [Nat.succ_mul,Nat.add_comm (n*_)]; exact Nat.add_le_add run.c_ok tail.c_ok

def solve := loop s small enough O P.budget le_rfl (Bank.start s)

/-- Each recovery uses a joint LP and one standard LP per support
coordinate. Only the dimensions are read from this trace. -/
def sizes : Ledger → Bill
  | .skip => .work .idle 0
  | .query => .query 1
  | .center _ _ => .work .idle 0
  | .seq a b => .seq (sizes a) (sizes b)
  | .recover d m => .seq (.lp 1 (pairVariables d m) (pairConstraints d m))
      (.lp m m (Simplex.rows m d))

omit [Nonempty J] [DecidableEq J] in
theorem sizes_spec (a : Ledger) (h : a.fits (D s) (M s)) :
    (sizes a).queries = a.queries ∧ (sizes a).programs = a.programs ∧
    (sizes a).fits (cols s) (rows s) := by
  induction a with
  | seq a b ha hb =>
    obtain ⟨u,v,e⟩ := ha h.1
    obtain ⟨x,y,f⟩ := hb h.2
    exact ⟨congrArg₂ (· + ·) u x,congrArg₂ (· + ·) v y,e,f⟩
  | recover i k =>
    obtain ⟨hd,hm⟩ := h
    refine ⟨rfl,rfl,⟨?_,?_⟩,?_,?_⟩ <;>
      simp only [cols,rows,pairVariables,pairConstraints,Simplex.rows] <;> omega
  | _ => exact ⟨rfl,rfl,trivial⟩

theorem verified :
    let z := solve s small enough O
    let a := sizes z.log
    InCube z.val.val ∧ dp P.p (P.F₀ z.val.val) z.val.val ≤ P.ε ∧
    a.queries ≤ P.budget * queries s ∧ a.programs ≤ P.budget * programs s ∧
    a.fits (cols s) (rows s) := by
  intro z a
  obtain ⟨u,v,e⟩ := sizes_spec s z.log z.sized
  exact ⟨z.val.property.1,P.accepted z.val.property.1 z.val.property.2,
    u.le.trans z.q_ok,v.le.trans z.l_ok,e⟩

end Drive
end FixedPoint.Draft
