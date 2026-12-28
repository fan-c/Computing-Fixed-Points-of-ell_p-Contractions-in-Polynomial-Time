import FixedPoint.Dyadic

/-! The L1 theorem for an arbitrary admissible evaluator and soundness of
all the choices allowed by the walk and the acceptance test. -/
noncomputable section
open Real Finset
namespace FixedPoint.One
variable {J : Type} [Fintype J] [Nonempty J] [DecidableEq J] {m : ℕ} [NeZero m]

namespace Input
variable (P : Input J)

def δ := P.γ * P.τ₀ / 32
omit [Nonempty J] [DecidableEq J] in
theorem tau : 0 < P.τ₀ ∧ P.τ₀ ≤ 1 := by unfold τ₀;constructor <;> linarith [P.pos,P.small]
omit [DecidableEq J] in
theorem delta : 0 < P.δ ∧ P.δ ≤ 1 := by
  unfold δ
  exact ⟨div_pos (mul_pos P.gamma.1 P.tau.1) (by norm_num),
    by nlinarith [mul_le_of_le_one_right P.gamma.1.le P.tau.2,P.gamma.2.1]⟩
def settings (p : J → Law (Fin P.mesh)) :
    Config (Fintype.card J) (transformed P.discounted p).g P.δ :=
  config _ _ _ (by exact_mod_cast Fintype.card_pos) (transformed P.discounted p).pos
    (transformed P.discounted p).half P.delta.1 P.delta.2

end Input

namespace Evaluator
variable {P : Input J} (a : Evaluator P)

def uses (p : J → Law (Fin P.mesh)) (b : Round P.discounted p P.τ₀) :=
  Produced (P.settings p) (a.oracle p (P.settings p).pos P.delta.1) b.c ∧
  ∀ i, b.est i = dist₁ (a.value (P.τ₀/4) (b.x i)) (b.x i)

theorem provide (p : J → Law (Fin P.mesh)) : ∃ b, a.uses p b := by
  let k := P.settings p
  let o := a.oracle p k.pos P.delta.1
  obtain ⟨c,h,hc⟩ := balance_using P.delta.1 k o
  obtain ⟨i,_,_⟩ := c.μ.exists_le (fun _ => 0)
  have hu : (univ : Finset c.A).Nonempty := ⟨i,mem_univ _⟩
  choose l _ hl using fun j => exists_min_image univ (fun i => c.z i j) hu
  choose r _ hr using fun j => exists_max_image univ (fun i => c.z i j) hu
  let x := fun i => physical p (c.z i)
  let b : Round P.discounted p P.τ₀ :=
    ⟨c,⟨k,o,h⟩,hc,l,r,fun j a => hl j a (mem_univ _),fun j a => hr j a (mem_univ _),
      fun i => dist₁ (a.value (P.τ₀/4) (x i)) (x i),fun i => a.test P.tau.1 (phys_cube p (hc.cube i))⟩
  exact ⟨b,h,fun _ => rfl⟩

theorem solve :
    ∃ n ≤ limit (Fintype.card J) P.mesh, ∃ x,
      Execution P.discounted P.τ₀ a.uses (fun _ => uniform P.mesh) n x ∧
      Dyadic x ∧ InCube x ∧ dist₁ (P.F x) x ≤ P.ε :=
  P.solve_using a.uses a.provide

end Evaluator

variable {f : Map J} {τ : ℝ} {uses : ∀ p : J → Law (Fin m), Round f p τ → Prop}
  {n : ℕ} {x : J → ℝ}

namespace Execution
omit [Nonempty J] in
theorem sound {p : J → Law (Fin m)} (e : Execution f τ uses p n x) :
    Dyadic x ∧ InCube x ∧ dist₁ (f.G x) x ≤ τ := by
  induction e with
  | next _ _ _ _ ih => exact ih
  | @done p y b _ i accept dy cube near =>
    refine ⟨dy,cube,?_⟩
    have hx := phys_cube p (b.spec.cube i)
    have h₁ := triangle (f.G y) (f.G (b.x i)) y
    have h₂ := triangle (f.G (b.x i)) (b.x i) y
    rw [symm (b.x i) y] at h₂
    have h₃ : 0 ≤ dist₁ y (b.x i) := sum_nonneg fun _ _ => abs_nonneg _
    have he : dist₁ (f.G (b.x i)) (b.x i) ≤ 7*τ/8 := by
      unfold Round.x;linarith [(abs_le.mp (b.error i)).1]
    have h := f.lip y (b.x i) cube hx
    linarith [mul_nonneg f.pos.le h₃]

omit [Nonempty J] in
theorem potential {p : J → Law (Fin m)} (e : Execution f τ uses p n x)
    {v : J → ℝ} (hv : InCube v) (fix : f.G v = v) (ht : 0 < τ)
    (size : (Fintype.card J:ℝ)/m ≤ f.g*τ/32)
    (k : J → Fin m) (hk : ∀ j, cellLo (k j) ≤ v j ∧ v j ≤ cellHi (k j)) :
    0 < n ∧ rexp (((n-1:ℕ):ℝ)*gain)*score p k ≤ 1 := by
  induction e with
  | @done p y b _ _ _ _ _ _ => exact ⟨Nat.one_pos,by simpa using score_le p k⟩
  | @next p n y b _ bad tail ih =>
    obtain ⟨hn,h⟩ := ih
    have hg := b.increase k (b.progress hv fix ht size k hk bad)
    have he : rexp ((n:ℝ)*gain) = rexp (((n-1:ℕ):ℝ)*gain)*rexp gain := by
      rw [← Real.exp_add,Nat.cast_sub hn,Nat.cast_one];ring_nf
    refine ⟨by omega,?_⟩
    rw [Nat.add_sub_cancel,he,mul_assoc]
    exact (mul_le_mul_of_nonneg_left hg (Real.exp_pos _).le).trans h

theorem length (e : Execution f τ uses (fun _ => uniform m) n x) (ht : 0 < τ)
    (size : (Fintype.card J:ℝ)/m ≤ f.g*τ/32) :
    n ≤ limit (Fintype.card J) m := by
  obtain ⟨v,hv,fix⟩ := f.fixed
  choose k hk using fun j => in_cell (m := m) (v j) (hv j)
  have h := (e.potential hv fix ht size k hk).2
  simp only [score,uniform,prod_const,card_univ] at h
  by_contra! hn
  have hle : (limit (Fintype.card J) m:ℝ) ≤ ((n-1:ℕ):ℝ) := by
    exact_mod_cast (show limit (Fintype.card J) m ≤ n-1 by omega)
  exact (exhausted (Fintype.card J) m).not_ge ((mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hle (by linarith [gain_bound] : 0 ≤ gain)))
    (by positivity)).trans h)

end Execution

theorem Input.soundness (P : Input J)
    {policy : ∀ p : J → Law (Fin P.mesh), Round P.discounted p P.τ₀ → Prop}
    (e : Execution P.discounted P.τ₀ policy (fun _ => uniform P.mesh) n x) :
    n ≤ limit (Fintype.card J) P.mesh ∧ Dyadic x ∧ InCube x ∧ dist₁ (P.F x) x ≤ P.ε :=
  ⟨e.length P.tau.1 P.size,e.sound.1,e.sound.2.1,P.transfer e.sound.2.1 e.sound.2.2⟩

end FixedPoint.One
