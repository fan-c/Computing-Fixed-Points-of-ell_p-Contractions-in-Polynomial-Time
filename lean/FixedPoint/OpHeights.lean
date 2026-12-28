import FixedPoint.OpBits

noncomputable section
namespace FixedPoint.Tariff.Signed
open One One.Paper

/-- On every span containing no interior mark the normalized CDF has
slope 2^k/Z for the same rational Z on all spans. Only the unnormalized
integer height is asserted to fit in t+1 bits. -/
def Heights (p : Axis) (t : ℕ) :=
  p.Rational ∧ ∃ Z : ℝ, Z ∈ Q ∧ 1 ≤ Z ∧ Z ≤ 2^t ∧
    ∀ l r : ℝ, l ≤ r → (∀ y ∈ p.marks, y ≤ l ∨ r ≤ y) →
      ∃ k : ℕ, k ≤ t ∧ (2:ℕ)^k ≤ 2^t ∧
        ∀ x, l ≤ x → x ≤ r → (p.F x-p.F l)*Z = 2^k*(x-l)

theorem heights_start : Heights Axis.start 0 := by
  refine ⟨⟨by simp [Axis.start],fun _ h => h⟩,1,Q.one_mem,le_rfl,by simp,?_⟩
  intro l r _ _
  exact ⟨0,le_rfl,le_rfl,by simp [Axis.start]⟩

theorem Heights.step {p : Axis} {t : ℕ} (h : Heights p t)
    (I : Interval) (a : I.l ∈ Q) (b : I.r ∈ Q) : Heights (p.update I) (t+1) := by
  obtain ⟨rat,Z,z,lo,hi,d⟩ := h
  have m := Q.sub_mem (rat.cdf _ b) (rat.cdf _ a)
  refine ⟨rat.update a b,Z*(1+p.mass I),Q.mul_mem z (Q.add_mem Q.one_mem m),?_,?_,?_⟩
  · exact one_le_mul_of_one_le_of_one_le lo (by linarith [p.nonneg I])
  · rw [pow_succ]
    exact mul_le_mul hi (by linarith [p.upper I]) (p.norm_pos I).le (by positivity)
  intro l r lr gap
  change ∀ y ∈ insert I.l (insert I.r p.marks), y ≤ l ∨ r ≤ y at gap
  obtain ⟨k,hk,_,e⟩ := d l r lr fun y hy => gap y (by simp [hy])
  have diff (x : ℝ) (u : l ≤ x) (v : x ≤ r) :
      ((p.update I).F x-(p.update I).F l)*(Z*(1+p.mass I)) =
        2^k*(x-l)+(p.extra I x-p.extra I l)*Z := by
    change ((p.F x+p.extra I x)/(1+p.mass I) - (p.F l+p.extra I l)/(1+p.mass I))*_ = _
    rw [← sub_div,mul_comm Z (1+p.mass I),← mul_assoc,
      div_mul_cancel₀ _ (p.norm_pos I).ne',← e x u v]
    ring
  by_cases out : r ≤ I.l ∨ I.r ≤ l
  · refine ⟨k,by omega,Nat.pow_le_pow_right (by decide) (by omega),?_⟩
    intro x u v
    have same : p.extra I x = p.extra I l := by
      rcases out with c|c
      · simp [Axis.extra,v.trans c,lr.trans c]
      · simp [Axis.extra_eq,Interval.project,min_eq_left c,min_eq_left (c.trans u)]
    rw [diff x u v,same,sub_self,zero_mul,add_zero]
  push Not at out
  have A := (gap I.l (by simp)).resolve_right out.1.not_ge
  have B := (gap I.r (by simp)).resolve_left out.2.not_ge
  refine ⟨k+1,Nat.succ_le_succ hk,Nat.pow_le_pow_right (by decide) (by omega),?_⟩
  intro x u v
  rw [diff x u v,Axis.extra_eq,Axis.extra_eq,I.stable (A.trans u) (v.trans B),
    I.stable A (lr.trans B),sub_sub_sub_cancel_right,e x u v,pow_succ]
  ring

variable {J : Type} [Fintype J] [Nonempty J] [DecidableEq J] {P : Input J}
  (L : BasicLP) (Y : Feed P)

/-- Used only for prefixes strictly before termination. -/
def replay (w : J → Axis) : ℕ → J → Axis
  | 0 => w
  | i+1 => replay (play L Y w).nextAxis i

theorem prefix_heights {w : J → Axis} {n q : ℕ} {x : J → ℝ}
    (tr : Trace L Y w n q x) {t : ℕ} (a : ∀ j, Heights (w j) t)
    {i : ℕ} (hi : i < n) :
    (∀ j, Heights (replay L Y w i j) (t+i)) ∧
      ∃ r s, Trace L Y (replay L Y w i) r s x ∧ i+r = n := by
  induction tr generalizing i t with
  | @done w k h =>
    have f : i = 0 := by omega
    subst i
    exact ⟨a,1,_,Trace.done k h,rfl⟩
  | @next w n q x fail rest ih =>
    cases i with
    | zero => exact ⟨a,n+1,_,Trace.next fail rest,Nat.zero_add _⟩
    | succ i =>
      have rat (j) := (a j).1
      have g (j) : Heights ((play L Y w).nextAxis j) (t+1) :=
        (a j).step _ (play_points L Y rat _ j) (play_points L Y rat _ j)
      obtain ⟨d,r,s,h,e⟩ := ih g (i:=i) (by omega)
      rw [show t+(i+1) = t+1+i by omega]
      exact ⟨d,r,s,h,by omega⟩

/-- At each visited round the height bound is on the axes with
which the solver obtains its actual remaining trace. -/
theorem solve_heights (i : ℕ) (hi : i < (One.Paper.solve L Y).n) :
    let w := replay L Y (fun _ => Axis.start) i
    i ≤ 3*Fintype.card J*(plan P).Λ ∧ (∀ j, Heights (w j) i) ∧
      ∃ r s, Trace L Y w r s (One.Paper.solve L Y).x ∧ i+r = (One.Paper.solve L Y).n := by
  have u := prefix_heights L Y (One.Paper.solve L Y).trace (fun _ => heights_start) hi
  rw [Nat.zero_add] at u
  have v := (One.Paper.headline L Y).2.2.2.1
  exact ⟨by omega,u⟩

end FixedPoint.Tariff.Signed
