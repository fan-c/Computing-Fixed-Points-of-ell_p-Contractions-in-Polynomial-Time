import Machine.BitWidth

noncomputable section
open Finset
namespace FixedPoint.Bits.Signed
open One One.Paper
variable {a : Raw} {t : ℕ} {D : ℝ}

def Slopes (p : Axis) (Z : ℝ) (t : ℕ) :=
  ∀ l r : ℝ, l ≤ r → (∀ y ∈ p.marks, y ≤ l ∨ r ≤ y) →
    ∃ k : ℕ, k ≤ t ∧ (2:ℕ)^k ≤ 2^t ∧
      ∀ x, l ≤ x → x ≤ r → (p.F x-p.F l)*Z = 2^k*(x-l)

theorem update_slopes {p : Axis} {Z : ℝ} (d : Slopes p Z t) (I : Interval) :
    Slopes (p.update I) (Z*(1+p.mass I)) (t+1) := by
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


structure Book (a : Raw) (t : ℕ) (D : ℝ) : Prop where
  whole : Whole D
  pos : 0 < D
  high : a.Z ≤ 2^t
  slopes : Slopes a.p a.Z t
  marks : ∀ x ∈ a.p.marks, On D x
  area : ∀ E, Whole E → ∀ x, On (D*E) x → On (D*E) (a.Z*a.p.F x)

theorem first : Book Raw.start 0 1 := by
  refine ⟨int1,zero_lt_one,by simp [Raw.start],?_,?_,?_⟩
  · intro l r _ _
    exact ⟨0,le_rfl,le_rfl,by simp [Raw.start,Axis.start]⟩
  · simp [Raw.start,Axis.start]
  · intro E _ x hx;simpa only [Raw.start,Axis.start,one_mul] using hx

namespace Book

theorem scaled (b : Book a t D) : On D a.Z := by
  simpa only [a.p.one,mul_one] using
    (b.area 1 int1 1 (int1.on (b.whole.mul int1)))

theorem update (b : Book a t D) (I : Interval) {U : ℝ} (u : Whole U) (v : 0 < U)
    (l : On (D*U) I.l) (r : On (D*U) I.r) :
    Book (a.step I) (t+1) (D*U) := by
  refine ⟨b.whole.mul u,mul_pos b.pos v,?_,update_slopes b.slopes I,?_,?_⟩
  · rw [pow_succ]
    exact mul_le_mul b.high (by linarith [a.p.upper I] : 1+a.p.mass I ≤ 2)
      (a.p.norm_pos I).le (by positivity)
  · intro x hx
    change x ∈ insert I.l (insert I.r a.p.marks) at hx
    simp only [mem_insert] at hx
    rcases hx with rfl|rfl|hx
    · exact l
    · exact r
    · exact (b.marks x hx).extend u
  · intro E e x hx
    have q : On (D*U*E) (I.project x) := by
      unfold Interval.project
      rw [max_def,min_def]
      split_ifs <;> first | exact hx | exact l.extend e | exact r.extend e
    have reg (y) (hy : On (D*U*E) y) : On (D*U*E) (a.Z*a.p.F y) := by
      rw [mul_assoc] at hy ⊢
      exact b.area _ (u.mul e) y hy
    have f : (a.step I).Z*(a.step I).p.F x =
        a.Z*a.p.F x + (a.Z*a.p.F (I.project x)-a.Z*a.p.F I.l) := by
      change a.Z*(1+a.p.mass I)*((a.p.F x+a.p.extra I x)/(1+a.p.mass I)) = _
      rw [mul_assoc,mul_div_cancel₀ _ (a.p.norm_pos I).ne',a.p.extra_eq]
      ring
    rw [f]
    exact (reg _ hx).add ((reg _ q).sub (reg _ (l.extend e)))

theorem piece (b : Book a t D) {x : ℝ} (hx : 0 ≤ x) :
    ∃ l k, On D l ∧ k ≤ t ∧ (a.p.F x-a.p.F l)*a.Z = (2:ℝ)^k*(x-l) := by
  classical
  let A := insert (0:ℝ) (a.p.marks.filter (· ≤ x))
  have pos : A.Nonempty := ⟨0,mem_insert_self _ _⟩
  let l := A.max' pos
  have h : l ∈ A := max'_mem _ _
  change l ∈ insert _ _ at h
  simp only [mem_insert,mem_filter] at h
  have le : l ≤ x := h.elim (fun e => e.symm ▸ hx) (fun q => q.2)
  have q : On D l := h.elim (fun e => e.symm ▸ int0.on b.whole) (fun q => b.marks _ q.1)
  obtain ⟨k,hk,_,f⟩ := b.slopes l x le (fun y hy => by
    by_cases w : y ≤ x
    · exact Or.inl (le_max' A _ (mem_insert_of_mem (mem_filter.mpr ⟨hy,w⟩)))
    · exact Or.inr (le_of_not_ge w))
  exact ⟨l,k,q,hk,f x le le_rfl⟩

end Book

namespace Raw
variable (a : Raw)

def factor (k : ℕ) : ℝ := 2*a.s+2*2^k

theorem numerator : Whole (2*a.s) := by
  rw [s,mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  exact intN _

theorem integral (k : ℕ) : Whole (a.factor k) :=
  a.numerator.add (int2.mul (int2.pow k))

theorem factor_pos (k : ℕ) : 0 < a.factor k := by
  have j := a.pos
  have : 0 < a.s := j.trans_le a.bounds.1
  unfold factor;positivity

end Raw

theorem Book.inverse (b : Book a t D) {H x : ℝ} (h : Whole H)
    (hx : 0 ≤ x) (g : On H (a.proxy.rank x)) :
    On (D*(H*∏ k ∈ range (t+1), a.factor k)) x := by
  obtain ⟨l,k,q,hk,f⟩ := b.piece hx
  have w : On D (a.Z*a.p.F l) := by
    simpa only [mul_one] using b.area 1 int1 l (q.extend int1)
  have y : Whole (D*(2*a.s)+2*(D*a.Z)) :=
    (b.whole.mul a.numerator).add (int2.mul b.scaled)
  rw [← mul_assoc]
  apply On.total _ a.integral (mem_range.mpr (Nat.lt_succ_of_le hk))
  have eq : D*H*a.factor k*x =
      (H*a.proxy.rank x)*(D*(2*a.s)+2*(D*a.Z)) +
        H*((2*2^k)*(D*l)-2*(D*(a.Z*a.p.F l))) := by
    unfold Raw.factor
    linear_combination -2*H*D * a.equation x - 2*H*D * f
  unfold On
  rw [eq]
  exact (Whole.mul g y).add (h.mul (((int2.mul (int2.pow k)).mul q).sub (int2.mul w)))

end FixedPoint.Bits.Signed
