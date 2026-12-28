import Machine.BitReward

noncomputable section
open Finset Real
namespace FixedPoint.RatGame
open EAH View
variable {J : Type} [Fintype J] [Nonempty J] [DecidableEq J]
  {P : Data J} {s : Scale (P.p-1) P.z}

namespace View.Ticket
variable {b d : State J} {w : View b} (t : w.Ticket s)

omit [Nonempty J] in
theorem prize_flat (j : J) {x y : ℝ} (h : sameOn (w.keys s j) x y) :
    t.prize j x = t.prize j y := by rw [prize,prize,t.flat j h]

def fixed_push (j : J) : Profile where
  marks := (w.axis j).marks ∪ w.keys s j
  f x := (w.axis j).f x*(1+t.prize j x/2)
  flat x y h := by
    rw [(w.axis j).flat x y (fun _ hu => h _ (mem_union_left _ hu)),
      t.prize_flat j (fun _ hu => h _ (mem_union_right _ hu))]

omit [Nonempty J] in
theorem fixed_push_size (j : J) : (t.fixed_push j).marks.card ≤ (w.axis j).marks.card + (3*(s.N+1)+1) :=
  (card_union_le _ _).trans (Nat.add_le_add le_rfl (w.key_count s j))

def fixed_after (d : State J) : State J where
  N := d.N
  m := d.m
  w j := (d.w j).step (fun i => t.prize j (d.center.u j i)) (fun _ => t.rounded_nonneg _ _)
  zero j i e := by simp only [Law.step,d.zero j i e,zero_mul,zero_div]

theorem fixed_model (h : Aligned s w d) (j : J) : (t.fixed_push j).Models (t.fixed_after d) j := by
  obtain ⟨_,cuts⟩ := h.cuts
  obtain ⟨a,ha,form⟩ := w.valid j
  have hf : b.form j (fun x => (w.axis j).f x/a) := by
    intro i x g
    rw [div_mul_eq_mul_div,form i x g,mul_div_cancel_left₀ _ ha.ne']
  let z := 1 + (d.w j).avg (fun i => t.prize j (d.center.u j i))/2
  have hz : 0 < z := by
    have u := (d.w j).ge (fun i => t.rounded_nonneg j (d.center.u j i))
    unfold z;positivity
  refine ⟨a*z,mul_pos ha hz,fun i x hx => ?_⟩
  change d.inter j i x at hx
  have hu : d.inter j i (d.center.u j i) := by
    dsimp [State.center,State.inter]
    constructor <;> linarith [hx.1,hx.2]
  have e := t.prize_flat j (x := d.center.u j i) (y := x)
    (fun u g => State.separated (h.separation j u g) hu hx)
  change (w.axis j).f x*(1+t.prize j x/2)*(d.hi j i-d.lo j i) =
    a*z*((d.w j).w i*(1+t.prize j (d.center.u j i)/2)/z)
  rw [cuts.form hf i x hx,e]
  field_simp

theorem fixed_progress (small : Room s) (h : Aligned s w d) {a : J → ℝ}
    (ha : InCube a) (fix : P.F a = a) :
    rexp gain * b.potential a P.ρ ≤ (t.fixed_after d).potential a P.ρ := by
  obtain ⟨_,c⟩ := h.cuts
  obtain ⟨sub⟩ := c.sub
  let R := fun j i => t.prize j (d.center.u j i)
  have ok : Valid d.w (d.whole a P.ρ) R := by
    refine ⟨fun _ _ => t.rounded_nonneg _ _,fun y hy => ?_,t.rounded_cost small h⟩
    apply t.rounded_cover ha fix (y := d.center.point y) (fun j => d.center.cube _ _)
    intro j
    have l := (hy j).1.trans (d.centered j (y j)).1
    have u := (d.centered j (y j)).2.trans (hy j).2
    rw [Atoms.point,abs_le]
    constructor <;> linarith
  exact (mul_le_mul_of_nonneg_left (sub.potential a P.ρ) (Real.exp_pos _).le).trans (mass_step ok)

end View.Ticket

namespace Bank
variable {n : ℕ}
def fixedAdvance (a : Bank s (n+1)) (hn : n+1 ≤ P.rounds) (cost : Room s)
    (t : a.view.Ticket s) : Bank s n where
  axis := t.fixed_push
  size j := by
    have h := (t.fixed_push_size j).trans (Nat.add_le_add (a.size j) le_rfl)
    rw [show P.rounds-n = P.rounds-(n+1)+1 by omega,Nat.succ_mul]
    exact h
  valid := by
    obtain ⟨d,h⟩ := a.view.align s
    refine ⟨t.fixed_after d,fun x hx fix => ?_,t.fixed_model h⟩
    have old := a.valid.choose_spec.1 x hx fix
    rw [Nat.cast_succ,add_mul,one_mul,Real.exp_add,mul_assoc] at old
    exact old.trans_le (mul_le_mul_of_nonneg_left (t.fixed_progress cost h hx fix) (Real.exp_pos _).le)

end Bank

namespace Drive
variable (s : Scale (P.p-1) P.z)
variable (small : Room s) (enough : Enough s) (O : Engine)

def fixedLoop : (n : ℕ) → n ≤ P.rounds → Bank s n → Result s n
  | 0, _, a => a.impossible.elim
  | n+1, hn, a => by
    let run := a.view.play s enough O
    rcases run.val with hit|z
    · refine ⟨hit,run.log,?_,?_,?_,?_,run.sized⟩
      · rw [Nat.succ_mul];exact run.q_ok.trans (Nat.le_add_left _ _)
      · rw [Nat.succ_mul];exact run.l_ok.trans (Nat.le_add_left _ _)
      · rw [Nat.succ_mul];exact run.f_ok.trans (Nat.le_add_left _ _)
      · rw [Nat.succ_mul];exact run.c_ok.trans (Nat.le_add_left _ _)
    let tail := fixedLoop n (by omega) (a.fixedAdvance hn small (a.view.select s z))
    refine ⟨tail.val,.seq run.log tail.log,?_,?_,?_,?_,⟨run.sized,tail.sized⟩⟩
    · rw [Nat.succ_mul,Nat.add_comm (n*_)]; exact Nat.add_le_add run.q_ok tail.q_ok
    · rw [Nat.succ_mul,Nat.add_comm (n*_)]; exact Nat.add_le_add run.l_ok tail.l_ok
    · rw [Nat.succ_mul,Nat.add_comm (n*_)]; exact Nat.add_le_add run.f_ok tail.f_ok
    · rw [Nat.succ_mul,Nat.add_comm (n*_)]; exact Nat.add_le_add run.c_ok tail.c_ok

def fixedSolve := fixedLoop s small enough O P.rounds le_rfl (Bank.start s)

theorem fixedVerified :
    let z := fixedSolve s small enough O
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
namespace FixedPoint.RatGame.Design
variable {J : Type} [Fintype J] [Nonempty J] (P : Data J)
variable [DecidableEq J]

def fixedRun (O : Engine) :=
  Drive.fixedSolve (scale P) (slack P) (enough P) O

theorem fixedHeadline (O : Engine) :
    let z := fixedRun P O
    let a := Drive.sizes z.log
    InCube z.val.val ∧ dp P.p (P.F₀ z.val.val) z.val.val ≤ P.ε ∧
    (a.queries:ℝ) ≤ P.bound 742 ∧ (a.programs:ℝ) ≤ P.bound 744 ∧
    a.fits (Drive.cols (scale P)) (Drive.rows (scale P)) ∧
    (Drive.cols (scale P):ℝ) ≤ P.bound 368 ∧ (Drive.rows (scale P):ℝ) ≤ P.bound 369 := by
  obtain ⟨x,h,q,l,cap⟩ := Drive.fixedVerified (scale P) (slack P) (enough P) O
  obtain ⟨q',l',m,n⟩ := resources P
  exact ⟨x,h,(Nat.cast_le.mpr q).trans (P.to_paper q'),(Nat.cast_le.mpr l).trans
    (P.to_paper l'),cap,P.to_paper m,P.to_paper n⟩

end FixedPoint.RatGame.Design
