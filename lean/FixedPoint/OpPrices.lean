import FixedPoint.OpPlan

noncomputable section
open Finset
namespace FixedPoint.Tariff.Signed

open One One.Paper Can
variable {J : Type} [Fintype J] [Nonempty J] {P : Input J} {b : Size} {R S : Ports}

structure CloudData (c : Cloud J) (R : Ports) where
  masses : ∀ i, c.μ.w i ∈ₚ R
  points : ∀ i j, c.z i j ∈ₚ R

omit [Fintype J] [Nonempty J] in
def CloudData.mono {c : Cloud J} (a : CloudData c R) (h : R ⊑ₚ S) : CloudData c S :=
  ⟨fun i => h (a.masses i),fun i j => h (a.points i j)⟩

def direction (v : Bool) : Can b R 1 (sgn v) := by
  cases v
  · exact one.neg
  · exact one.up (by decide)

def integralPower {z : ℤ} {q : ℝ} (r : Can b R 0 q) (u : Can b R 5 (z:ℝ))
    (h : |(z:ℝ)| ≤ b.H) : Can b R 12 (q^z) := by
  have natPow (i : ℕ) (v : Can b R 6 (i:ℝ)) (w : (i:ℝ) ≤ b.H) :
      Can b R 10 (q^i) := by
    have hi : i ≤ b.H := by exact_mod_cast w
    have f := v.floor (by rw [Nat.floor_natCast];exact hi.trans b.pow)
    rw [Nat.floor_natCast] at f
    exact (r.raised f hi).up (by decide)
  apply (zero.le u).choose (l:=11)
  · intro hz
    have t : 0 ≤ z := by exact_mod_cast hz
    have e := Int.toNat_of_nonneg t
    rw [abs_of_nonneg hz] at h
    rw [← e] at u h ⊢
    rw [zpow_natCast]
    push_cast at u h
    exact (natPow _ (u.up (by decide)) h).up (by decide)
  · intro hz
    have t : z ≤ 0 := by exact_mod_cast (le_of_not_ge hz)
    have e := Int.toNat_of_nonneg (neg_nonneg.mpr t)
    rw [abs_of_nonpos (le_of_not_ge hz)] at h
    have v := u.neg
    rw [← Int.cast_neg,← e] at h v
    rw [← neg_neg z,← e,zpow_neg,zpow_natCast,← one_div]
    push_cast at v h
    exact one.div (natPow _ v h)

omit [Nonempty J] in
def moment {a : Plan} {x : J → ℝ} (step : a.h ∈ₚ R) (ratio : a.q ∈ₚ R)
    (v : ∀ j, Can b R 3 (x j)) (hx : a.lattice x)
    (rad : dist₁ x 0 ≤ (b.H:ℝ)*a.h) (s : Sign J) :
    Can b R 12 (a.weight s x) := by
  apply integralPower (read ratio)
  · rw [a.exponent hx]
    exact ((direction _).mul (v _)).div (read step)
  · rw [a.exponent hx,abs_div,abs_mul,abs_of_pos a.step.1,
      show |sgn s.2| = 1 by cases s.2 <;> norm_num [sgn],one_mul]
    apply (div_le_iff₀ a.step.1).mpr
    refine le_trans ?_ rad
    simpa [dist₁] using single_le_sum (s:=univ) (f:=fun j => |x j|)
      (fun i _ => abs_nonneg _) (mem_univ s.1)

theorem Fits.dim (f : Fits b P) : Fintype.card J ≤ b.H := by have := f.axes;omega

theorem Fits.signs (f : Fits b P) : Fintype.card (Sign J) ≤ b.H := by
  rw [Fintype.card_prod,Fintype.card_bool]
  have := f.axes;omega

variable [DecidableEq J] {o : Operator J} {n : ℕ}

theorem Fits.cols (f : Fits b P) (z : Slot (plan P) o n) :
    Fintype.card (Sign J × z.c.A) ≤ b.H := by
  rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_bool,mul_comm (Fintype.card J) 2]
  exact (Nat.mul_le_mul_left _ z.small).trans f.pool

theorem Fits.old (f : Fits b P) (z : Slot (plan P) o n) :
    Fintype.card z.c.A ≤ b.H := z.small.trans (by have := f.axes;omega)

def shifted (a : Header P R) {c : Cloud J} (m : CloudData c R)
    (i : Sign J × c.A) (j : J) : Can b R 3 (One.pool (plan P).h c i j) := by
  have d : Can b R 1 (dir i.1 j) := by
    unfold dir;split
    · exact direction _
    · exact zero.up (by decide)
  exact (read (m.points i.2 j)).add ((read a.step).mul d)

def price (f : Fits b P) (a : Header P R) {z : Slot (plan P) o n}
    (hn : n < (plan P).K) (m : CloudData z.c R) (i : Sign J × z.c.A) :
    Can b R 18 ((plan P).prices z.c i) := by
  have w : n+1 ≤ b.H := by have := f.limit;omega
  have g : (n:ℝ)*(plan P).h + (plan P).h ≤ (b.H:ℝ)*(plan P).h := by
    rw [← add_one_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast w) (plan P).step.1.le
  have small (u) : dist₁ (z.c.z u) 0 ≤ (b.H:ℝ)*(plan P).h :=
    (z.radius u).trans (by linarith [(plan P).step.1])
  have big : dist₁ (One.pool (plan P).h z.c i) 0 ≤ (b.H:ℝ)*(plan P).h := by
    refine (triangle _ (z.c.z i.2) _).trans ?_
    rw [One.pool,moved (plan P).step.1]
    linarith [z.radius i.2]
  unfold Plan.prices
  apply total (k:=16) f.signs
  intro s
  have num := moment a.step a.ratio (shifted (b:=b) a m i)
    ((plan P).moved_lattice (z.grid i.2) i.1) big s
  exact num.div (avg (μ:=z.c.μ) (f.old z) (fun u => read (m.masses u))
    (fun u => moment a.step a.ratio (fun j => (read (m.points u j)).up (by decide))
      (z.grid u) (small u) s))

end FixedPoint.Tariff.Signed
