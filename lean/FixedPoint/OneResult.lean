import FixedPoint.OneRound
import Mathlib.Analysis.Complex.ExponentialBounds

/-! The complete L1 path and round bound. Each inner call has a witness
consisting of the actual signed walk, a sparse law and its trimming. -/
noncomputable section
open Finset Real
namespace FixedPoint.One

variable {J : Type} [Fintype J] [DecidableEq J] {m : ℕ} [NeZero m]
  {f : Map J} {p : J → Law (Fin m)} {τ : ℝ}

def uniform (m : ℕ) [NeZero m] : Law (Fin m) where
  w _ := 1/(m:ℝ)
  pos _ := by positivity
  total := by simp [ne_of_gt (show 0 < (m:ℝ) by exact_mod_cast NeZero.pos m)]

def score (p : J → Law (Fin m)) (k : J → Fin m) := ∏ j, (p j).w (k j)

omit [DecidableEq J] [NeZero m] in
theorem score_le (p : J → Law (Fin m)) (k : J → Fin m) : score p k ≤ 1 := by
  apply prod_le_one (fun i _ => (p i).pos _)
  intro i _
  exact (single_le_sum (f := (p i).w) (fun j _ => (p i).pos j) (mem_univ _)).trans_eq (p i).total

def gain := log 2/2

theorem gain_bound : 1/4 ≤ gain := by
  have h := Real.log_le_sub_one_of_pos (by norm_num : 0 < (2:ℝ)⁻¹)
  rw [Real.log_inv] at h
  unfold gain;linarith

/-- Extra density assigned to a rewarded band. -/
def boost := rexp 1 - 1

theorem boost_pos : 0 < boost := by
  unfold boost
  linarith [Real.exp_one_gt_d9]

theorem boost_le : boost ≤ 2 := by
  unfold boost
  linarith [Real.exp_one_lt_d9]

namespace Round
variable (b : Round f p τ)

def update (j : J) := (p j).step (fun i => (2*boost)*flag (b.hit j i))
  (fun _ => mul_nonneg (by have := boost_pos; positivity) (flag_nonneg _))

theorem weight (j : J) (i : Fin m) :
    (b.update j).w i = (p j).w i * (1+boost*flag (b.hit j i)) / (1+boost*b.q j) := by
  simp only [update,Law.step,Law.scale,q];ring

theorem exp_weight (j : J) (i : Fin m) :
    (b.update j).w i = (p j).w i * rexp (flag (b.hit j i)) / (1+boost*b.q j) := by
  rw [b.weight]
  by_cases hi : b.hit j i
  · rw [flag_yes hi,boost];ring
  · rw [flag_no hi,Real.exp_zero];ring

theorem increase (k : J → Fin m) (h : ∃ j, b.hit j (k j)) :
    rexp gain * score p k ≤ score b.update k := by
  have hp (j : J) : 0 ≤ b.q j := (p j).ge (fun _ => flag_nonneg _)
  have pos := boost_pos
  have hn : 0 < ∏ j, (1+boost*b.q j) := prod_pos fun i _ => by have := hp i;positivity
  have he : (∏ j, (1+boost*b.q j)) ≤ rexp (1/2) := by
    refine (prod_le_prod (fun i _ => by have := hp i;positivity)
      (g := fun i => rexp (boost*b.q i)) (fun i _ => ?_)).trans ?_
    · rw [add_comm];exact Real.add_one_le_exp _
    · rw [← Real.exp_sum,Real.exp_le_exp,← mul_sum]
      exact (mul_le_mul_of_nonneg_left b.cost pos.le).trans (by linarith [boost_le])
  have hf : rexp 1 ≤ ∏ j, rexp (flag (b.hit j (k j))) := by
    obtain ⟨i,hi⟩ := h
    rw [← Real.exp_sum,Real.exp_le_exp]
    have hl := single_le_sum (s := univ) (f := fun j => flag (b.hit j (k j)))
      (fun _ _ => flag_nonneg _) (mem_univ i)
    dsimp only at hl
    rw [flag_yes hi] at hl
    exact hl
  have hc : rexp gain * (∏ j, (1+boost*b.q j)) ≤ rexp 1 := by
    refine (mul_le_mul_of_nonneg_left he (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add,Real.exp_le_exp]
    unfold gain
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  unfold score
  simp_rw [exp_weight]
  rw [prod_div_distrib,prod_mul_distrib,le_div_iff₀ hn,mul_comm (rexp gain),mul_assoc]
  exact mul_le_mul_of_nonneg_left (hc.trans hf) (prod_nonneg fun j _ => (p j).pos _)

end Round

inductive Execution (f : Map J) (τ : ℝ)
    (uses : ∀ p : J → Law (Fin m), Round f p τ → Prop) :
    (J → Law (Fin m)) → ℕ → (J → ℝ) → Prop where
  | done {p y} (b : Round f p τ) (used : uses p b) (i : b.c.A) (accept : b.est i ≤ 3*τ/4)
      (dy : Dyadic y) (cube : InCube y) (near : dist₁ y (b.x i) ≤ τ/16) : Execution f τ uses p 1 y
  | next {p n y} (b : Round f p τ) (used : uses p b) (bad : b.fail) (tail : Execution f τ uses b.update n y) :
      Execution f τ uses p (n+1) y

abbrev Run (f : Map J) (τ : ℝ) := Execution (m := m) f τ (fun _ _ => True)

def limit (d m : ℕ) := ⌊(d:ℝ)*log m/gain⌋₊+1

theorem exhausted (d m : ℕ) [NeZero m] :
    1 < rexp ((limit d m:ℝ)*gain) * (1/(m:ℝ))^d := by
  have hm : 0 < (m:ℝ) := by exact_mod_cast NeZero.pos m
  have hg : 0 < gain := lt_of_lt_of_le (by norm_num) gain_bound
  have hh := (div_lt_iff₀ hg).mp (Nat.lt_floor_add_one ((d:ℝ)*log m/gain))
  rw [← Real.log_lt_log_iff (by norm_num) (by positivity),Real.log_one,
    Real.log_mul (by positivity) (by positivity),Real.log_pow,one_div,Real.log_inv,Real.log_exp]
  unfold limit
  push_cast
  linarith

variable [Nonempty J]

theorem contraction_run_using (f : Map J) (ht : 0 < τ)
    (uses : ∀ p : J → Law (Fin m), Round f p τ → Prop)
    (provide : ∀ p, ∃ b, uses p b)
    (size : (Fintype.card J:ℝ)/m ≤ f.g*τ/32) :
    ∃ n ≤ limit (Fintype.card J) m, ∃ x, Execution f τ uses (fun _ => uniform m) n x ∧
      Dyadic x ∧ InCube x ∧ dist₁ (f.G x) x ≤ τ := by
  obtain ⟨v,hv,fix⟩ := f.fixed
  choose k hk using fun j => in_cell (m := m) (v j) (hv j)
  let T := limit (Fintype.card J) m
  have loop (fuel t : ℕ) (p : J → Law (Fin m)) (time : t+fuel=T)
      (hot : rexp ((t:ℝ)*gain) * (1/(m:ℝ))^(Fintype.card J) ≤ score p k) :
      ∃ n ≤ fuel, ∃ x, Execution f τ uses p n x ∧ Dyadic x ∧ InCube x ∧ dist₁ (f.G x) x ≤ τ := by
    induction fuel generalizing t p with
    | zero =>
      rw [Nat.add_zero] at time
      subst t
      exact ((exhausted _ _).not_ge (hot.trans (score_le p k))).elim
    | succ n ih =>
      obtain ⟨b,useb⟩ := provide p
      by_cases bad : b.fail
      · have h := b.increase k (b.progress hv fix ht size k hk bad)
        have h' := (mul_le_mul_of_nonneg_left hot (Real.exp_pos gain).le).trans h
        obtain ⟨i,hi,x,path,hx⟩ := ih (t+1) b.update (by omega)
          (by rw [Nat.cast_succ,add_mul,one_mul,add_comm,Real.exp_add,mul_assoc];exact h')
        exact ⟨i+1,Nat.succ_le_succ hi,x,.next b useb bad path,hx⟩
      · unfold Round.fail at bad
        push_neg at bad
        obtain ⟨i,hi⟩ := bad
        obtain ⟨x,dy,cube,close,res⟩ := b.good ht hi
        exact ⟨1,Nat.succ_le_succ (Nat.zero_le _),x,.done b useb i hi dy cube close,dy,cube,res⟩
  exact loop T 0 (fun _ => uniform m) (Nat.zero_add _) (by simp [score,uniform])

theorem contraction_run (f : Map J) (ht : 0 < τ) (ht' : τ ≤ 1)
    (size : (Fintype.card J:ℝ)/m ≤ f.g*τ/32) :
    ∃ n ≤ limit (Fintype.card J) m, ∃ x, Run f τ (fun _ => uniform m) n x ∧
      Dyadic x ∧ InCube x ∧ dist₁ (f.G x) x ≤ τ :=
  contraction_run_using f ht (fun _ _ => True)
    (fun p => ⟨(round_exists f p ht ht').some,trivial⟩) size

structure Input (J : Type) [Fintype J] where
  F : (J → ℝ) → J → ℝ
  ε : ℝ
  pos : 0 < ε
  small : ε ≤ 1
  cube : ∀ x, InCube x → InCube (F x)
  lip : ∀ x y, InCube x → InCube y → dist₁ (F x) (F y) ≤ dist₁ x y

namespace Input
variable (P : Input J)

def γ := P.ε / (8*Fintype.card J)
def τ₀ := P.ε/2

omit [DecidableEq J] in
theorem gamma : 0 < P.γ ∧ P.γ ≤ 1/2 ∧ P.γ*Fintype.card J ≤ P.ε/8 := by
  have hd : 1 ≤ (Fintype.card J:ℝ) := by exact_mod_cast Fintype.card_pos
  have hp := P.pos
  rw [γ]
  refine ⟨by positivity,(div_le_iff₀ (by positivity)).mpr (by linarith [P.small]),?_⟩
  field_simp;linarith

def discounted : Map J where
  g := P.γ
  pos := P.gamma.1
  half := P.gamma.2.1
  G x i := (1-P.γ)*P.F x i
  cube x hx j := ⟨mul_nonneg (by linarith [P.gamma.2.1]) (P.cube x hx j).1,
    mul_le_one₀ (by linarith [P.gamma.1]) (P.cube x hx j).1 (P.cube x hx j).2⟩
  lip x y hx hy := by
    have hp : 0 ≤ 1-P.γ := by linarith [P.gamma.2.1]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (P.lip x y hx hy) hp)
    simp only [dist₁,← mul_sub,abs_mul,abs_of_nonneg hp,mul_sum];exact le_rfl

def mesh : ℕ := 2^Params.degree (P.γ*P.τ₀/(32*Fintype.card J))

omit [DecidableEq J] in
theorem size : (Fintype.card J:ℝ)/P.mesh ≤ P.γ*P.τ₀/32 := by
  have hd : 0 < (Fintype.card J:ℝ) := by exact_mod_cast Fintype.card_pos
  have ht : 0 < P.τ₀ := div_pos P.pos (by norm_num)
  have h := Params.degree_ok (div_pos (mul_pos P.gamma.1 ht) (by positivity : (0:ℝ) < 32*Fintype.card J))
  rw [div_pow,one_pow,le_div_iff₀ (by positivity)] at h
  unfold mesh
  push_cast
  rw [le_div_iff₀ (by norm_num)]
  refine le_trans (le_of_eq ?_) h
  ring

instance mesh_pos : NeZero P.mesh := ⟨by unfold mesh;positivity⟩

omit [DecidableEq J] in
theorem transfer {x : J → ℝ} (hx : InCube x) (res : dist₁ (P.discounted.G x) x ≤ P.τ₀) :
    dist₁ (P.F x) x ≤ P.ε := by
  apply (triangle _ (P.discounted.G x) _).trans
  have h : dist₁ (P.F x) (P.discounted.G x) ≤ P.γ * Fintype.card J := by
    refine (sum_le_sum (s := univ) (g := fun _ => P.γ) (fun j _ => ?_)).trans_eq (by simp [mul_comm])
    change |P.F x j-(1-P.γ)*P.F x j| ≤ P.γ
    rw [show P.F x j-(1-P.γ)*P.F x j = P.γ*P.F x j by ring,
      abs_of_nonneg (mul_nonneg P.gamma.1.le (P.cube x hx j).1)]
    exact mul_le_of_le_one_right P.gamma.1.le (P.cube x hx j).2
  unfold τ₀ at res
  linarith [P.gamma.2.2,P.pos]

theorem solve_using (uses : ∀ p : J → Law (Fin P.mesh), Round P.discounted p P.τ₀ → Prop)
    (provide : ∀ p, ∃ b, uses p b) :
    ∃ n ≤ limit (Fintype.card J) P.mesh, ∃ x,
      Execution P.discounted P.τ₀ uses (fun _ => uniform P.mesh) n x ∧ Dyadic x ∧ InCube x ∧
      dist₁ (P.F x) x ≤ P.ε := by
  obtain ⟨n,hn,x,run,dy,hx,res⟩ := contraction_run_using P.discounted
    (show 0 < P.τ₀ by unfold τ₀;linarith [P.pos]) uses provide P.size
  exact ⟨n,hn,x,run,dy,hx,P.transfer hx res⟩

theorem solve :
    ∃ n ≤ limit (Fintype.card J) P.mesh, ∃ x,
      Run P.discounted P.τ₀ (fun _ => uniform P.mesh) n x ∧ Dyadic x ∧ InCube x ∧
      dist₁ (P.F x) x ≤ P.ε := by
  apply P.solve_using (fun _ _ => True)
  intro p
  exact ⟨(round_exists P.discounted p (by unfold τ₀;linarith [P.pos])
    (by unfold τ₀;linarith [P.small])).some,trivial⟩

end Input
end FixedPoint.One
