import FixedPoint.RationalUpdate

noncomputable section
open Finset Real
namespace FixedPoint.RatGame
open EAH View
namespace Data
variable {J : Type} [Fintype J] [Nonempty J] (P : Data J)

def rounds := 64*Fintype.card J*Params.degree P.ρ+1

theorem rounds_ok : 1 < rexp ((P.rounds:ℝ)*gain)*P.ρ^Fintype.card J := by
  have g : 1/64 ≤ gain := by
    unfold gain
    rw [le_sub_iff_add_le,Real.le_log_iff_exp_le (by norm_num : (0:ℝ)<3/2)]
    have ht := (abs_le.mp (Real.exp_bound (x := 1/64+3/8) (by norm_num)
      (n := 4) (by norm_num))).2
    norm_num [sum_range_succ,Nat.factorial] at ht
    linarith
  have h := P.rho_pos
  have a := Real.log_le_log (by positivity) (Params.degree_ok h)
  rw [Real.log_pow,one_div,Real.log_inv] at a
  have l : -(Params.degree P.ρ:ℝ) ≤ log P.ρ := by
    linarith [mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos
      (by norm_num : (0:ℝ)<2)) (Nat.cast_nonneg (α := ℝ) (Params.degree P.ρ))]
  rw [← Real.log_lt_log_iff (by norm_num) (by positivity),Real.log_one,
    Real.log_mul (by positivity) (by positivity),Real.log_exp,Real.log_pow]
  have b := mul_le_mul_of_nonneg_left g (Nat.cast_nonneg (α := ℝ) P.rounds)
  unfold rounds at b ⊢
  push_cast at b ⊢
  linarith [mul_le_mul_of_nonneg_left l (Nat.cast_nonneg (α := ℝ) (Fintype.card J))]

end Data

variable {J : Type} [Fintype J] [Nonempty J] [DecidableEq J]
  {P : Data J} {s : Scale (P.p-1) P.z}

def Live (P : Data J) (n : ℕ) (b : State J) :=
  ∀ a, InCube a → P.F a = a → 1 < rexp ((n:ℝ)*gain)*b.potential a P.ρ

structure Bank (s : Scale (P.p-1) P.z) (n : ℕ) where
  axis : J → Profile
  size : ∀ j, (axis j).marks.card ≤ (P.rounds-n)*(3*(s.N+1)+1)
  valid : ∃ b, Live P n b ∧ ∀ j, (axis j).Models b j

namespace Bank

variable {n : ℕ}

def start (s : Scale (P.p-1) P.z) : Bank s P.rounds where
  axis _ := Profile.initial
  size _ := by simp [Profile.initial]
  valid := by
    refine ⟨P.start,fun a ha _ => ?_,(Store.start P.toProblem).models⟩
    exact P.rounds_ok.trans_le
      (mul_le_mul_of_nonneg_left (P.warm ha) (Real.exp_pos _).le)

def view (a : Bank s n) : View a.valid.choose := ⟨a.axis,a.valid.choose_spec.2⟩

theorem impossible (a : Bank s 0) : False := by
  obtain ⟨x,hx,fix⟩ := P.fixed_point
  obtain ⟨b,h,_⟩ := a.valid
  have u := h x hx fix
  simp only [Nat.cast_zero,zero_mul,Real.exp_zero,one_mul] at u
  exact u.not_ge (mass_le b.w _)

def advance (a : Bank s (n+1)) (hn : n+1 ≤ P.rounds) (cost : Budget s)
    (t : a.view.Ticket s) : Bank s n where
  axis := t.push
  size j := by
    have h := (t.push_size j).trans (Nat.add_le_add (a.size j) le_rfl)
    rw [show P.rounds-n = P.rounds-(n+1)+1 by omega,Nat.succ_mul]
    exact h
  valid := by
    obtain ⟨d,h⟩ := a.view.align s
    refine ⟨t.after d,fun x hx fix => ?_,t.model h⟩
    have old := a.valid.choose_spec.1 x hx fix
    rw [Nat.cast_succ,add_mul,one_mul,Real.exp_add,mul_assoc] at old
    exact old.trans_le (mul_le_mul_of_nonneg_left (t.progress cost h hx fix) (Real.exp_pos _).le)

end Bank

namespace Drive
variable (s : Scale (P.p-1) P.z)
def queries := steps s * Inner.steps s.shape
def programs := steps s*(1+Inner.steps s.shape)+(1+steps s)
def D := max (Inner.dim s.shape) (dim s)
def M := max (Inner.steps s.shape) (steps s)
def cols := pairVariables (D s) (M s)
def rows := pairConstraints (D s) (M s)

abbrev Result (n : ℕ) :=
  Paid (n*queries s) (n*programs s) (n*queries s) (n*steps s) (D s) (M s) (Success P)

variable (small : Budget s) (enough : Enough s) (O : Engine)

def loop : (n : ℕ) → n ≤ P.rounds → Bank s n → Result s n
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

def solve := loop s small enough O P.rounds le_rfl (Bank.start s)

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
    a.queries ≤ P.rounds * queries s ∧ a.programs ≤ P.rounds * programs s ∧
    a.fits (cols s) (rows s) := by
  intro z a
  obtain ⟨u,v,e⟩ := sizes_spec s z.log z.sized
  exact ⟨z.val.property.1,P.success z.val.property.1 z.val.property.2,
    u.le.trans z.q_ok,v.le.trans z.l_ok,e⟩

end Drive
end FixedPoint.RatGame
