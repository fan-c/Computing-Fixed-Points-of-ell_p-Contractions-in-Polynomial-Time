import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring

/-! Finite distributions for both games. The type of indices may include repeated moves. -/
noncomputable section
open Finset
namespace PolyOracle

structure Law (A : Type) [Fintype A] where
  w : A → ℝ
  pos : ∀ a, 0 ≤ w a
  total : ∑ a, w a = 1

namespace Law
variable {A B : Type} [Fintype A] [Fintype B] (μ : Law A)

def avg (f : A → ℝ) : ℝ := ∑ a, μ.w a * f a

theorem mono {f g : A → ℝ} (h : ∀ a, f a ≤ g a) : μ.avg f ≤ μ.avg g :=
  sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (h a) (μ.pos a)

@[simp] theorem const (c : ℝ) : μ.avg (fun _ => c) = c := by
  rw [avg, ← sum_mul, μ.total, one_mul]

theorem le {f : A → ℝ} {b : ℝ} (h : ∀ a, f a ≤ b) : μ.avg f ≤ b :=
  (μ.mono (g := fun _ => b) h).trans_eq (μ.const b)

theorem ge {f : A → ℝ} {b : ℝ} (h : ∀ a, b ≤ f a) : b ≤ μ.avg f :=
  (μ.const b).symm.le.trans (μ.mono h)

theorem add (f g : A → ℝ) : μ.avg (fun a => f a + g a) = μ.avg f + μ.avg g := by
  simp only [avg, mul_add, sum_add_distrib]

theorem sub (f g : A → ℝ) : μ.avg (fun a => f a - g a) = μ.avg f - μ.avg g := by
  simp only [avg, mul_sub, sum_sub_distrib]

theorem scale (c : ℝ) (f : A → ℝ) :
    μ.avg (fun a => c * f a) = c * μ.avg f := by
  simp only [avg, mul_sum]
  exact sum_congr rfl fun _ _ => by ring

theorem right (f : A → ℝ) (c : ℝ) :
    μ.avg (fun a => f a * c) = μ.avg f * c := by
  simp only [avg, sum_mul, mul_assoc]

theorem sum (f : A → B → ℝ) :
    μ.avg (fun a => ∑ b, f a b) = ∑ b, μ.avg (fun a => f a b) := by
  simp only [avg, mul_sum]
  rw [sum_comm]

theorem abs_le (f : A → ℝ) : |μ.avg f| ≤ μ.avg (fun a => |f a|) := by
  unfold avg
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun a _ => ?_)
  rw [abs_mul, abs_of_nonneg (μ.pos a)]

theorem exists_le (f : A → ℝ) : ∃ a, 0 < μ.w a ∧ f a ≤ μ.avg f := by
  by_contra! h
  obtain ⟨a, ha⟩ : ∃ a, 0 < μ.w a := by
    by_contra! H
    have := sum_nonpos (s := univ) fun a _ => H a
    rw [μ.total] at this
    norm_num at this
  have H : μ.avg (fun _ => μ.avg f) < μ.avg f := by
    unfold avg
    refine sum_lt_sum (fun b _ => ?_) ⟨a, mem_univ _, ?_⟩
    · rcases (μ.pos b).eq_or_lt with hb | hb
      · rw [← hb, zero_mul, zero_mul]
      · exact mul_le_mul_of_nonneg_left (h b hb).le hb.le
    · exact mul_lt_mul_of_pos_left (h a ha) ha
  rw [μ.const] at H
  exact (lt_irrefl _) H

variable {A H : Type} [Fintype A] [Fintype H] [DecidableEq H] (μ : Law A)

abbrev Support := {i // 0 < μ.w i}

theorem sum_support (f : A → ℝ) :
    (∑ i : μ.Support, μ.w i * f i) = μ.avg f := by
  have h := Fintype.sum_subtype_add_sum_subtype (fun i => 0 < μ.w i)
    (fun i => μ.w i * f i)
  rw [sum_eq_zero (s := (univ : Finset {a // ¬ 0 < μ.w a}))
    (f := fun i => μ.w i * f i) (fun i _ => by
      dsimp only
      rw [le_antisymm (le_of_not_gt i.property) (μ.pos i),zero_mul]), add_zero] at h
  exact h

def onSupport : Law μ.Support :=
  ⟨fun i => μ.w i, fun i => μ.pos i, by simpa using μ.sum_support (fun _ => 1)⟩

variable {J : Type} [Fintype J]

def Basic (μ : Law A) (v : A → J → ℝ) :=
  LinearIndependent ℝ (fun i : μ.Support => ((1:ℝ),v i.val))

theorem Basic.card {μ : Law A} {v : A → J → ℝ} (h : μ.Basic v) :
    Fintype.card μ.Support ≤ Fintype.card J + 1 := by
  simpa [Module.finrank_prod,Module.finrank_pi,Nat.add_comm] using
    (show LinearIndependent ℝ _ from h).fintype_card_le_finrank

omit [Fintype J] in
theorem direction (μ : Law A) (v : A → J → ℝ) (pen : A → ℝ) (h : ¬μ.Basic v) :
    ∃ c : A → ℝ, (∀ i, μ.w i = 0 → c i = 0) ∧ (∑ i, c i) = 0 ∧
      (∀ j, ∑ i, c i * v i j = 0) ∧ (∑ i, c i * pen i) ≤ 0 ∧ ∃ i, c i < 0 := by
  classical
  rw [Basic,Fintype.linearIndependent_iff] at h
  push_neg at h
  obtain ⟨k,hk,a,ha⟩ := h
  let c := fun i => if hi : 0 < μ.w i then k ⟨i,hi⟩ else 0
  have hz (i) (hi : μ.w i = 0) : c i = 0 := by simp [c,hi]
  have eq (u : A → ℝ) : ∑ i, c i * u i = ∑ i : μ.Support, k i * u i.val := by
    rw [← Fintype.sum_subtype_add_sum_subtype (fun i => 0 < μ.w i)]
    have ht : ∀ i : {i // ¬0 < μ.w i}, c i = 0 := fun i =>
      hz _ (le_antisymm (le_of_not_gt i.property) (μ.pos i))
    simp only [ht,zero_mul,sum_const_zero,add_zero]
    exact sum_congr rfl (fun i _ => by simp [c,i.property])
  have h₀ : ∑ i, c i = 0 := by
    have h₁ := congrArg Prod.fst hk
    simpa [Prod.fst_sum] using (show (∑ i, c i * 1) = 0 from
      (eq (fun _ => 1)).trans (by simpa [Prod.fst_sum] using h₁))
  have h₁ (j) : ∑ i, c i * v i j = 0 := by
    rw [eq (fun i => v i j)]
    simpa [Prod.snd_sum,sum_apply] using congrArg (fun x : ℝ × (J → ℝ) => x.2 j) hk
  have ha' : c a ≠ 0 := by simpa [c,a.property] using ha
  have neg : ∃ i, c i < 0 := by
    by_contra! hn
    exact ha' ((sum_eq_zero_iff_of_nonneg (fun i _ => hn i)).mp h₀ a (mem_univ _))
  have pos : ∃ i, 0 < c i := by
    by_contra! hn
    exact ha' ((sum_eq_zero_iff_of_nonpos (fun i _ => hn i)).mp h₀ a (mem_univ _))
  rcases le_total (∑ i, c i * pen i) 0 with h|h
  · exact ⟨c,hz,h₀,h₁,h,neg⟩
  obtain ⟨i,hi⟩ := pos
  exact ⟨fun i => -c i,fun j hj => by simp [hz j hj],by simp [h₀],
    fun j => by simp [neg_mul,h₁],by simpa [neg_mul] using h, i, neg_lt_zero.mpr hi⟩


def supp (μ : Law A) := univ.filter (fun i => 0 < μ.w i)

omit [Fintype J] in
theorem eliminate (μ : Law A) (v : A → J → ℝ) (pen : A → ℝ) (h : ¬μ.Basic v) :
    ∃ ν : Law A, ν.supp ⊂ μ.supp ∧
      (∀ j, ν.avg (fun i => v i j) = μ.avg (fun i => v i j)) ∧ ν.avg pen ≤ μ.avg pen := by
  classical
  obtain ⟨c,hz,hc,hv,hp,i,hi⟩ := μ.direction v pen h
  let s := univ.filter (fun i => c i < 0)
  obtain ⟨a,ha,hm⟩ := exists_min_image s (fun i => μ.w i / -c i)
    ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  have hn : 0 < -c a := neg_pos.mpr (mem_filter.mp ha).2
  let t := μ.w a / -c a
  have ht : 0 ≤ t := div_nonneg (μ.pos _) hn.le
  have hw (j) : 0 ≤ μ.w j + t*c j := by
    rcases lt_or_ge (c j) 0 with hj|hj
    · have h' := (le_div_iff₀ (neg_pos.mpr hj)).mp (hm j (mem_filter.mpr ⟨mem_univ _,hj⟩))
      dsimp [t]; linarith
    · exact add_nonneg (μ.pos _) (mul_nonneg ht hj)
  let ν : Law A := ⟨fun j => μ.w j + t*c j,hw,
    by rw [sum_add_distrib,← mul_sum,hc,μ.total];ring⟩
  have eq (u : A → ℝ) : ν.avg u = μ.avg u + t*∑ i,c i*u i := by
    simp only [ν,avg,add_mul,mul_assoc,sum_add_distrib,mul_sum]
  refine ⟨ν,⟨?_,?_⟩,fun j => by rw [eq,hv,mul_zero,add_zero],?_⟩
  · intro j hj
    have hy := (mem_filter.mp hj).2
    apply mem_filter.mpr
    refine ⟨mem_univ _,lt_of_le_of_ne (μ.pos j) ?_⟩
    intro h'
    simp [ν,h'.symm,hz j h'.symm] at hy
  · intro hs
    have hp' : 0 < μ.w a := lt_of_le_of_ne (μ.pos a) (fun e => hn.ne (by simp [hz a e.symm]))
    have hν : 0 < μ.w a + t*c a := (mem_filter.mp (hs (mem_filter.mpr ⟨mem_univ a,hp'⟩))).2
    have hh : t*(-c a) = μ.w a := div_mul_cancel₀ _ hn.ne'
    linarith
  · rw [eq]
    exact add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos ht hp)

end Law
end PolyOracle
