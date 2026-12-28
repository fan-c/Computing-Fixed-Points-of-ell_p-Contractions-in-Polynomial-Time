import FixedPoint.Adaptive

/-! A uniform initial density, represented for analysis independently of the
unknown fixed point. The mesh is an accounting device, not an operation in
the arithmetic running time of the algorithm. -/
noncomputable section
open Finset
namespace FixedPoint
namespace Mesh

def regular (ρ : ℝ) (D i : ℕ) :=
  if i ≤ D then min (i * ρ / 2) (1-ρ) else if i = D + 1 then 1-ρ/2 else 1

theorem size_step {ρ : ℝ} {D : ℕ} (hp : 0 < ρ) (large : 2 ≤ D*ρ) (i : ℕ) :
    regular ρ D i ≤ regular ρ D (i+1) ∧ regular ρ D (i+1) ≤ regular ρ D i + ρ/2 := by
  rcases lt_trichotomy i D with h|h|h
  · simp only [regular,if_pos h.le,if_pos (Nat.succ_le_of_lt h),Nat.cast_succ,min_def]
    split_ifs <;> constructor <;> linarith
  · subst i
    have hh : 1 - ρ ≤ D * ρ / 2 := by linarith
    simp only [regular,if_pos le_rfl,if_neg (Nat.not_succ_le_self D),if_true,min_eq_right hh]
    constructor <;> linarith
  · have hh : i + 1 ≠ D + 1 := by omega
    simp only [regular,if_neg (not_le.mpr h),if_neg (show ¬i+1 ≤ D by omega),if_neg hh]
    split <;> constructor <;> linarith

structure Fine (ρ : ℝ) where
  N : ℕ
  m : Mesh N
  short : ∀ i < N, m.cut (i+1) ≤ m.cut i + ρ/2
  lower : m.respects ρ
  upper : m.respects (1-ρ)

def fine {ρ : ℝ} (hp : 0 < ρ) (hr : ρ ≤ 1/2) : Fine ρ := by
  let D := ⌈2/ρ⌉₊
  have large : 2 ≤ (D:ℝ)*ρ := (div_le_iff₀ hp).mp (Nat.le_ceil _)
  have hD : 2 ≤ D := by
    suffices (2:ℝ) ≤ D by exact_mod_cast this
    by_contra! h
    nlinarith
  let m : Mesh (D+2) := ⟨regular ρ D,by simp [regular,min_eq_left (show 0 ≤ 1-ρ by linarith)],
    by simp [regular],monotone_nat_of_le_succ (fun i => (size_step hp large i).1)⟩
  refine ⟨D+2,m, fun i _ => (size_step hp large i).2,?_,?_⟩
  · have h : m.cut 2 = ρ := by
      change regular ρ D 2 = ρ
      rw [regular, if_pos hD, min_eq_left] <;> norm_num
      linarith
    exact h ▸ m.respects_cut (i := 2)
  · have h : m.cut D = 1-ρ := by
      change regular ρ D D = 1-ρ
      rw [regular,if_pos le_rfl,min_eq_right]
      linarith
    exact h ▸ m.respects_cut (i := D)

variable {ρ : ℝ} (f : Fine ρ)

/-- Select a length-ρ interval whose intersecting pieces are wholly close. -/
theorem target {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) (hp : 0 < ρ) (hr : ρ ≤ 1/2) :
    ∃ a : ℝ, 0 ≤ a ∧ a + ρ ≤ 1 ∧ ∀ i < f.N,
      a < f.m.cut (i+1) → f.m.cut i < a+ρ →
      s-ρ ≤ f.m.cut i ∧ f.m.cut (i+1) ≤ s+ρ := by
  by_cases hl : s ≤ ρ
  · refine ⟨0,le_rfl,by linarith,fun i hi _ h => ?_⟩
    have h₀ := f.m.mono (Nat.zero_le i)
    rw [f.m.start] at h₀
    rcases f.lower i hi with hh|hh <;> constructor <;> linarith [hs.1]
  by_cases hu : 1-ρ ≤ s
  · refine ⟨1-ρ,by linarith,by linarith,fun i hi h _ => ?_⟩
    have h₁ := f.m.mono (Nat.succ_le_of_lt hi)
    rw [f.m.finish] at h₁
    rcases f.upper i hi with hh|hh <;> constructor <;> linarith [hs.2]
  · exact ⟨s-ρ/2,by linarith,by linarith,fun i hi _ _ => by
      constructor <;> linarith [f.short i hi]⟩

def clip (a ρ x : ℝ) := min (max x a) (a+ρ)

theorem charge {a x y : ℝ} {p : Prop} (hp : 0 < ρ) (h : x ≤ y)
    (cover : a < y → x < a+ρ → p) :
    clip a ρ y - clip a ρ x ≤ (y-x)*flag p := by
  by_cases hh : p
  · rw [flag_yes hh,mul_one]
    simp only [clip,max_def,min_def]
    split_ifs <;> linarith
  · rw [flag_no hh,mul_zero]
    by_cases hy : a < y
    · have hx : a+ρ ≤ x := le_of_not_gt (fun he => hh (cover hy he))
      rw [clip,clip,max_eq_left (by linarith : a ≤ x),max_eq_left (by linarith : a ≤ y),
        min_eq_right hx,min_eq_right (hx.trans h),sub_self]
    · have hy' := le_of_not_gt hy
      simp [clip,max_eq_right hy',max_eq_right (h.trans hy')]

theorem full {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) (hp : 0 < ρ) (hr : ρ ≤ 1/2) :
    ρ ≤ f.m.massLaw.avg (fun i => flag
      (s-ρ ≤ f.m.cut i.val ∧ f.m.cut (i.val+1) ≤ s+ρ)) := by
  obtain ⟨a,ha,hb,h⟩ := target f hs hp hr
  calc
    ρ = clip a ρ (f.m.cut f.N) - clip a ρ (f.m.cut 0) := by
      rw [f.m.start,f.m.finish,clip,clip,max_eq_left (by linarith : a ≤ 1),min_eq_right hb,
        max_eq_right ha,min_eq_left (by linarith : a ≤ a+ρ)]
      ring
    _ = ∑ i : Fin f.N, (clip a ρ (f.m.cut (i.val+1)) - clip a ρ (f.m.cut i.val)) := by
      rw [Fin.sum_univ_eq_sum_range (fun i => clip a ρ (f.m.cut (i+1)) - clip a ρ (f.m.cut i)),
        sum_range_sub (fun i => clip a ρ (f.m.cut i))]
    _ ≤ _ := sum_le_sum fun i _ => charge hp (f.m.mono (Nat.le_succ i.val)) (h i i.isLt)

end Mesh

variable {J : Type} [Fintype J] [Nonempty J] [DecidableEq J]
namespace Problem
variable (P : Problem J)

omit [DecidableEq J] in
theorem small_rho : P.ρ ≤ 1/2 := by
  have hd : 1 ≤ (Fintype.card J:ℝ) := by exact_mod_cast Fintype.card_pos
  rw [ρ,div_le_iff₀ (by linarith)]
  linarith [mul_le_one₀ P.gamma_bound P.hε.le P.hε1]

def start : State J :=
  let f := Mesh.fine P.rho_pos P.small_rho
  ⟨f.N,fun _ => f.m,fun _ => f.m.massLaw, fun _ _ he => sub_eq_zero.mpr he.symm⟩

theorem warm {s : J → ℝ} (hs : InCube s) :
    P.ρ ^ Fintype.card J ≤ P.start.potential s P.ρ :=
  initial_mass P.start.w (P.start.inner s P.ρ) P.rho_pos.le
    (fun j => Mesh.full (Mesh.fine P.rho_pos P.small_rho) (hs j) P.rho_pos P.small_rho)

end Problem

/-- Adaptive run theorem. The two inputs are local partition and optimization
primitives. No execution transcript, reward oracle, or reference solution is given. -/
theorem adaptive_run (P : Problem J) (primitives : Backend P.ζ)
    (partition : ∀ b : State J, Nonempty (Prepared P b)) :
    ∃ t ≤ P.budget, ∃ x, Path P P.start t x ∧ InCube x ∧ dp P.p (P.F₀ x) x ≤ P.ε := by
  obtain ⟨s,hs,fix⟩ := P.fixed_point
  obtain ⟨t,ht,x,h⟩ := path_exists P primitives partition hs fix P.start 0 P.budget
    (Nat.zero_add _) (by simpa using P.warm hs)
  exact ⟨t,ht,x,h,h.accepts.1,P.accepted h.accepts.1 h.accepts.2⟩


/-- Any sequence of failed rounds, including the empty sequence. -/
inductive Failures (P : Problem J) : State J → ℕ → Prop where
  | empty (b) : Failures P b 0
  | more {b n} (r : Prepared P b) {w' : J → Law (Fin r.t.N)} (h : Failed P r.a r.t.w w')
      (tail : Failures P (r.after w' h) n) : Failures P b (n+1)

variable {P : Problem J}

theorem Failures.bound {b : State J} {n : ℕ} (h : Failures P b n)
    {s : J → ℝ} (hs : InCube s) (fix : P.F s = s) :
    Real.exp ((n:ℝ)*gain) * b.potential s P.ρ ≤ 1 := by
  induction h with
  | empty b => simpa [State.potential] using mass_le b.w (b.whole s P.ρ)
  | @more b n r w' h tail ih =>
    rw [Nat.cast_succ,add_mul,one_mul,Real.exp_add,mul_assoc]
    exact (mul_le_mul_of_nonneg_left (r.gain_bound hs fix h) (Real.exp_pos _).le).trans ih

/-- This assertion is universal over choices of partitions, cuts, LP optima,
hypotheses, and the order of ties. It needs no external primitive assumption. -/
theorem no_full_failure (P : Problem J) : ¬ Failures P P.start P.budget := by
  intro h
  obtain ⟨s,hs,fix⟩ := P.fixed_point
  exact (budget_exhausted _ P.rho_pos).not_ge
    ((mul_le_mul_of_nonneg_left (P.warm hs) (Real.exp_pos _).le).trans (h.bound hs fix))

omit [Nonempty J] [DecidableEq J] in
theorem Path.prefix_of_lt {b : State J} {n x} (h : Path P b n x) :
    ∀ k < n, Failures P b k := by
  induction h with
  | hit r =>
    intro k hk
    obtain rfl : k = 0 := by omega
    exact .empty _
  | next r h _ ih =>
    intro k hk
    cases k with
    | zero => exact .empty _
    | succ k => exact .more r h (ih k (Nat.lt_of_succ_lt_succ hk))

/-- Universal correctness for a complete trace, even when the partitions vary. -/
theorem path_soundness {t x} (h : Path P P.start t x) :
    t ≤ P.budget ∧ InCube x ∧ dp P.p (P.F₀ x) x ≤ P.ε := by
  exact ⟨le_of_not_gt (fun ht => no_full_failure P (h.prefix_of_lt _ ht)), h.accepts.1,
    P.accepted h.accepts.1 h.accepts.2⟩

end FixedPoint
