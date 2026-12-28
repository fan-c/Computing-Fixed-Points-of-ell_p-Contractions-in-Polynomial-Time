import FixedPoint.Recovery

/-! Construct an EAH trace from a GER, central cuts and an exact LP primitive.
The set M of primal moves is arbitrary. A coordinate cut consumes one
position and makes no call to the response procedure. -/
noncomputable section
open Finset Real
namespace FixedPoint.EAH

variable {I M S : Type} [Fintype I] {P : Box I} {U : Rows I M} {ζ ν R : ℝ}

def Rows.pull {A : Type} (U : Rows I M) (m : A → M) : Rows I A :=
  ⟨fun a => U.c (m a), fun a => U.g (m a), fun a => U.bounded (m a)⟩

def Box.project (P : Box I) (c : I → ℝ) (i : I) := max (P.lo i) (min (P.hi i) (c i))

omit [Fintype I] in
theorem Box.proj_mem (valid : ∀ i, P.lo i ≤ P.hi i) (c : I → ℝ) :
    P.inside (P.project c) :=
  fun i => ⟨le_max_left _ _, max_le (valid i) (min_le_left _ _)⟩

omit [Fintype I] in
theorem Box.far {c : I → ℝ} (hν : 0 < ν) (h : ¬ near ν c (P.project c)) :
    ∃ i, (∀ x, P.inside x → c i + ν ≤ x i) ∨ (∀ x, P.inside x → x i + ν ≤ c i) := by
  unfold near at h
  push_neg at h
  obtain ⟨i,hi⟩ := h
  refine ⟨i, ?_⟩
  by_cases hc : c i < P.lo i
  · left
    have hle : min (P.hi i) (c i) ≤ P.lo i := (min_le_right _ _).trans hc.le
    rw [project, max_eq_left hle, abs_of_neg (sub_neg.mpr hc)] at hi
    intro x hx
    linarith [(hx i).1]
  · right
    by_cases hhi : P.hi i < c i
    · have hh : P.hi i ≤ P.project c i := by
        unfold project
        rw [min_eq_left hhi.le]
        exact le_max_right _ _
      have hle : P.project c i ≤ c i := max_le (le_of_not_gt hc) (min_le_right _ _)
      rw [abs_of_nonneg (sub_nonneg.mpr hle)] at hi
      intro x hx
      linarith [(hx i).2]
    · rw [project, min_eq_right (le_of_not_gt hhi), max_eq_right (le_of_not_gt hc),
        sub_self, abs_zero] at hi
      exact (hν.not_ge hi.le).elim

/-- External central-cut primitive. The inclusion and shrink conditions are
independent of the game, projection rule and complete history of past cuts. -/
structure Central (I S : Type) [Fintype I] (ν R : ℝ) where
  start : S
  center : S → I → ℝ
  body : S → Set (I → ℝ)
  vol : S → ℝ
  initial : ∀ y, (∑ i, (y i)^2) ≤ R^2 → y ∈ body start
  vol_init : vol start ≤ R ^ Fintype.card I
  lower : ∀ s x, (∀ y, near ν x y → y ∈ body s) → ν ^ Fintype.card I ≤ vol s
  cut : ∀ s (g : I → ℝ), (∃ i, g i ≠ 0) →
    ∃ s', vol s' ≤ vol s * rexp (-1/(2*(Fintype.card I:ℝ)+2)) ∧
      ∀ y ∈ body s, (∑ i, g i * center s i) ≤ ∑ i, g i * y i → y ∈ body s'

theorem initial_cube (C : Central I S ν R) (hν : ν ≤ 1)
    (hr : 9*(Fintype.card I:ℝ) ≤ R^2) (bounded : ∀ i, -2 ≤ P.lo i ∧ P.hi i ≤ 2)
    (x : I → ℝ) (hx : P.inside x) (y : I → ℝ) (hy : near ν x y) : y ∈ C.body C.start := by
  apply C.initial
  refine (sum_le_sum (g := fun _ => (9:ℝ)) fun i _ => ?_).trans ?_
  · obtain ⟨a,b⟩ := bounded i
    obtain ⟨l,u⟩ := hx i
    obtain ⟨p,q⟩ := abs_le.mp (hy i)
    nlinarith [mul_nonneg (show 0 ≤ 3-y i by linarith) (show 0 ≤ 3+y i by linarith)]
  · simpa [mul_comm] using hr


def NextCut (C : Central I S ν R) (P : Box I) (U : Rows I M) (ζ : ℝ)
    (s t : S) (m : Option M) : Prop :=
  C.vol t ≤ C.vol s * rexp (-1/(2*(Fintype.card I:ℝ)+2)) ∧
    ∀ (A : Type) [Fintype A] (ms : A → M), (∀ a, m = some a → ∃ k, ms k = a) →
      Legal P (U.pull ms) ζ ν (C.body s) (C.body t)

def Constant (U : Rows I M) (ζ : ℝ) := ∃ m, U.c m ≤ ζ ∧ ∀ i, U.g m i = 0

variable {Stop : Prop}

/-- A call may stop the entire run, return a constant row, or determine a cut. -/
theorem nextCut (C : Central I S ν R) (s : S) (valid : ∀ i, P.lo i ≤ P.hi i)
    (hν : 0 < ν) (ger : ∀ x, P.inside x → Stop ∨ ∃ m, U.u m x ≤ ζ) :
    Stop ∨ Constant U ζ ∨ ∃ t m, NextCut C P U ζ s t m := by
  classical
  let c := C.center s
  have hp := Box.proj_mem valid c
  by_cases close : near ν c (P.project c)
  · obtain he | ⟨m,hm⟩ := ger _ hp
    · exact Or.inl he
    by_cases hn : ∃ i, U.g m i ≠ 0
    case neg =>
      push_neg at hn
      exact Or.inr (Or.inl ⟨m, by simpa [Rows.u,hn] using hm, hn⟩)
    obtain ⟨t,hv,h⟩ := C.cut s (U.g m) hn
    right; right
    refine ⟨t,some m,hv,fun _ _ ms stored => ?_⟩
    obtain ⟨k,hk⟩ := stored m rfl
    refine ⟨c, Or.inr (Or.inr ⟨k,P.project c,hp,close,?_,?_⟩)⟩
    · change U.u (ms k) _ ≤ _
      rwa [hk]
    · intro y hy hh
      apply h y hy
      change U.u (ms k) c ≤ U.u (ms k) y at hh
      rw [hk, Rows.u, Rows.u, add_le_add_iff_left] at hh
      exact hh
  · right; right
    obtain ⟨i,hip | hip⟩ := Box.far hν close
    · obtain ⟨t,hv,h⟩ := C.cut s (fun j => if j = i then 1 else 0) ⟨i, by simp⟩
      refine ⟨t,none,hv,fun _ _ _ _ => ⟨c, Or.inl ⟨i,hip,?_⟩⟩⟩
      intro y hy hi
      exact h y hy (by simpa [ite_mul] using hi)
    · obtain ⟨t,hv,h⟩ := C.cut s (fun j => if j = i then -1 else 0) ⟨i, by simp⟩
      refine ⟨t,none,hv,fun _ _ _ _ => ⟨c, Or.inr (Or.inl ⟨i,hip,?_⟩)⟩⟩
      intro y hy hi
      exact h y hy (by simpa [ite_mul] using hi)


variable (C : Central I S ν R)

/- The response at step n is requested only after the preceding n cuts. -/
include C in
theorem cut_prefix (valid : ∀ i, P.lo i ≤ P.hi i) (hν : 0 < ν)
    (ger : ∀ x, P.inside x → Stop ∨ ∃ m, U.u m x ≤ ζ) (n : ℕ) :
    Stop ∨ Constant U ζ ∨
      ∃ (s : ℕ → S) (m : ℕ → Option M), s 0 = C.start ∧
      ∀ i < n, NextCut C P U ζ (s i) (s (i+1)) (m i) := by
  induction n with
  | zero => exact Or.inr (Or.inr ⟨fun _ => C.start, fun _ => none, rfl, by simp⟩)
  | succ n ih =>
    obtain e | e | ⟨s,m,h₀,h⟩ := ih
    · exact Or.inl e
    · exact Or.inr (Or.inl e)
    obtain e | e | ⟨t,b,hb⟩ := nextCut C (s n) valid hν ger
    · exact Or.inl e
    · exact Or.inr (Or.inl e)
    right; right
    refine ⟨fun i => if i = n+1 then t else s i, fun i => if i = n then b else m i,
      by simp [h₀], ?_⟩
    intro i hi
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|h'
    · simpa using hb
    · simpa [h'.ne, hi.ne] using h i h'


/-- The two external primitives. The LP is only invoked on the recorded rows,
possibly padded with copies when a step used a coordinate cut. -/
structure Kit (I : Type) [Fintype I] (ζ : ℝ) where
  State : Type
  ν : ℝ
  R : ℝ
  pos : 0 < ν
  le : ν ≤ 1
  rad : 9*(Fintype.card I:ℝ) ≤ R^2
  radius : 0 < R
  gap : 2*Fintype.card I*ν ≤ ζ/2
  central : Central I State ν R
  lp : ∀ (P : Box I), (∀ i, P.lo i ≤ P.hi i) → (∀ i, -2 ≤ P.lo i ∧ P.hi i ≤ 2) →
    ∀ V : Rows I (Fin (cutBudget (Fintype.card I) R ν)), Nonempty (LP P V)

def Kit.N (K : Kit I ζ) := cutBudget (Fintype.card I) K.R K.ν

def Batch (K : Kit I ζ) (P : Box I) (U : Rows I M) : Prop :=
  ∃ (ms : Fin K.N → M) (μ : Law (Fin K.N)),
    Fintype.card {i // 0 < μ.w i} ≤ Fintype.card I + 1 ∧
    Recovered ζ μ (fun i (x : {b // P.inside b}) => U.u (ms i) x.val)

theorem solve (K : Kit I ζ) (valid : ∀ i, P.lo i ≤ P.hi i)
    (bounded : ∀ i, -2 ≤ P.lo i ∧ P.hi i ≤ 2)
    (ger : ∀ x, P.inside x → Stop ∨ ∃ m, U.u m x ≤ ζ) :
    Stop ∨ Batch K P U := by
  classical
  let C := K.central
  obtain he | ⟨m,hc,hg⟩ | ⟨s,m,h₀,h⟩ := cut_prefix C valid K.pos ger K.N
  · exact Or.inl he
  · let k : Fin K.N := ⟨0,Nat.zero_lt_succ _⟩
    let μ : Law (Fin K.N) := ⟨fun i => if i = k then 1 else 0, fun _ => by dsimp only; split <;> norm_num,
      by simp⟩
    refine Or.inr ⟨fun _ => m, μ, ?_, .immediate k (by simp [Law.avg, μ]) ?_⟩
    · have hi : Function.Injective (fun _ : {a // 0 < μ.w a} => ()) := by
        intro i j _
        have h₁ : i.val = k := by by_contra h; simpa [μ,h] using i.property
        have h₂ : j.val = k := by by_contra h; simpa [μ,h] using j.property
        exact Subtype.ext (h₁.trans h₂.symm)
      exact (Fintype.card_le_of_injective _ hi).trans (by simp)
    · intro x; simpa [Rows.u, hg] using hc
  · have tr : ∀ (A : Type) [Fintype A] (ms : A → M),
        (∀ i < K.N, ∀ a, m i = some a → ∃ k, ms k = a) → Nonempty (Trace P (U.pull ms) ζ K.ν K.R) := by
      intro A _ ms stored
      refine ⟨⟨fun n => C.body (s n), fun n => C.vol (s n), ?_, ?_,
        fun n => C.lower (s n), fun i hi => (h i hi).2 A ms (stored i hi), fun i hi => (h i hi).1⟩⟩
      · dsimp only; rw [h₀]; exact initial_cube C K.le K.rad bounded
      · dsimp only; rw [h₀]; exact C.vol_init
    obtain ⟨_,_,m₀,_⟩ : ∃ i < K.N, ∃ a, m i = some a := by
      by_contra! hn
      obtain ⟨ht⟩ := tr Empty Empty.elim fun i hi a ha => (hn i hi a ha).elim
      exact no_hope K.radius K.pos K.gap ht P.lo (fun i => ⟨le_rfl, valid i⟩) (fun a => a.elim)
    let ms := fun i : Fin K.N => (m i.val).getD m₀
    obtain ⟨ht⟩ := tr _ ms fun i hi a ha => ⟨⟨i,hi⟩,by simp [ms,ha]⟩
    obtain ⟨lp⟩ := K.lp P valid bounded (U.pull ms)
    exact Or.inr ⟨ms,lp.μ,lp.sparse, .cuts K.radius K.pos K.gap ht lp id
      (fun _ => rfl) (fun x => ⟨x.val, x.property, fun _ _ => rfl⟩)⟩

end FixedPoint.EAH
