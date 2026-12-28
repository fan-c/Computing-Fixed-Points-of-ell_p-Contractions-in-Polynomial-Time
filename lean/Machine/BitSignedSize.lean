import Machine.BitRankScale

noncomputable section
open Finset
namespace FixedPoint.Bits.Signed
open One One.Paper
variable {J : Type} [Fintype J] [Nonempty J] (P : Input J)

def pitch := 16384*(Fintype.card J)^2*(plan P).Λ^2
def bump := pitch P + (rounds P+3)*(rounds P+1)
def spanBits := rounds P * bump P

theorem pitch_eq : (pitch P:ℝ) * (plan P).h = 1 := by
  have a := (plan P).logs.1
  have h : 0 < ((plan P).Λ:ℝ) := by linarith
  have f : 0 < (Fintype.card J:ℝ) := by exact_mod_cast Fintype.card_pos
  unfold pitch Plan.h
  rw [show (plan P).d = (Fintype.card J:ℝ) from rfl]
  push_cast
  field_simp
  ring

theorem pitch_pos : 0 < (pitch P:ℝ) := by
  have h := pitch_eq P
  by_contra! c
  linarith [mul_nonpos_of_nonpos_of_nonneg c (plan P).step.1.le]

theorem lattice {z : J → ℝ} (hz : (plan P).lattice z) (j : J) :
    On (pitch P) (clip z j) := by
  have a : On (pitch P) (z j) := by
    obtain ⟨i,u⟩ := hz j
    unfold On;rw [u,mul_left_comm,pitch_eq,mul_one]
    exact ⟨i,rfl⟩
  change On _ (max 0 (min 1 (z j)))
  rw [max_def,min_def]
  split_ifs <;> first | exact int0.on (intN _) | exact int1.on (intN _) | exact a

variable {P} {t : ℕ} {D : ℝ} {a : Raw}

def factorAll (P : Input J) (a : Raw) (t : ℕ) :=
  (pitch P:ℝ) * ∏ k ∈ range (t+1), a.factor k

theorem scale (P : Input J) (b : Book a t D) (h : t < rounds P) :
    Whole (factorAll P a t) ∧ 0 < factorAll P a t ∧ factorAll P a t ≤ 2^bump P := by
  refine ⟨(intN _).mul (Whole.prod _ _ fun i _ => a.integral i),
    mul_pos (pitch_pos P) (prod_pos fun i _ => a.factor_pos _),?_⟩
  have f (k) (hk : k ∈ range (t+1)) : a.factor k ≤ (2:ℝ)^(rounds P+3) := by
    have g := grow (show k ≤ rounds P from (mem_range.mp hk).le.trans h)
    have e := b.high.trans (grow h.le)
    unfold Raw.factor
    rw [pow_add]
    linarith [a.bounds.2,a.pos]
  unfold factorAll bump
  rw [pow_add]
  refine mul_le_mul (bitNat _) ?_ (prod_pos fun i _ => a.factor_pos _).le (by positivity)
  refine (prod_le_prod (fun i _ => (a.factor_pos i).le) f).trans ?_
  rw [prod_const,card_range,← pow_mul]
  exact grow (Nat.mul_le_mul_left _ (by omega))

def Stored (P : Input J) (a : Raw) (t : ℕ) :=
  ∃ D, Book a t D ∧ D ≤ 2^(t*bump P)

variable {z : J → Raw} {Y : Feed P}
theorem location (j : J) (b : Book (z j) t D)
    {x : J → ℝ} (hx : (plan P).lattice x) :
    On (D*factorAll P (z j) t) (physical (mode z) x j) := by
  apply b.inverse (intN (pitch P)) (physical_cube _ _ _).1
  rw [show (z j).proxy.rank (physical (mode z) x j) = clip x j from rank_exact (mode z) x j]
  exact lattice _ hx j

theorem enlarged {j : J} (h : Stored P (z j) t) (time : t < rounds P) :
    ∃ D, Whole D ∧ 0 < D ∧ D ≤ 2^((t+1)*bump P) ∧
      ∀ x, (plan P).lattice x → On D (physical (mode z) x j) := by
  obtain ⟨D,b,u⟩ := h
  obtain ⟨i,p,c⟩ := scale P b time
  refine ⟨_,b.whole.mul i,mul_pos b.pos p,?_,fun _ hx => location j b hx⟩
  rw [Nat.succ_mul,pow_add]
  exact mul_le_mul u c p.le (by positivity)

theorem save (b : Group (transformed Y (mode z)) (plan P))
    (h : ∀ j, Stored P (z j) t) (time : t < rounds P) (j : J) :
    Stored P (next z b.box j) (t+1) := by
  obtain ⟨D,p,u⟩ := h j
  obtain ⟨i,v,c⟩ := scale P p time
  refine ⟨_,p.update _ i v (location j p (b.grid _)) (location j p (b.grid _)),?_⟩
  rw [Nat.succ_mul,pow_add]
  exact mul_le_mul u c v.le (by positivity)

variable [DecidableEq J] {L : BasicLP} {n q : ℕ} {x : J → ℝ}

theorem bounded (r : History L Y z n q x) (l : Live P (axes z) t)
    (h : ∀ j, Stored P (z j) t) (j : J) : Short (spanBits P) (x j) := by
  induction r generalizing t with
  | @done w i ok =>
    obtain ⟨D,d,p,v,f⟩ := enlarged (h j) l.time
    exact (f _ ((play L Y (mode w)).grid i)).short d p
      (v.trans (grow (Nat.mul_le_mul_right _ l.time))) ((play L Y (mode w)).cube i j)
  | @next w n q x fail _ ih =>
    exact ih (advance w _ l fail) (save _ h l.time)

theorem answer (L : BasicLP) (Y : Feed P) :
    let a := solve L Y
    InCube a.x ∧ (∀ j, Short (spanBits P) (a.x j)) ∧ dist₁ (P.F a.x) a.x ≤ P.ε ∧
    a.n ≤ rounds P ∧ a.n*(plan P).K ≤ rounds P*(plan P).K ∧ a.q ≤ rounds P*perRound P := by
  obtain ⟨u,g⟩ := endpoint L Y
  exact ⟨u,bounded (solve L Y).trace (uniformLive P) (fun _ => ⟨1,first,by simp⟩),g⟩

end FixedPoint.Bits.Signed
