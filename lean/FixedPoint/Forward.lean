import FixedPoint.Paid
import FixedPoint.CutArithmetic
import FixedPoint.FiniteScans

/-! A forward EAH controller. Terminal payloads and rows are produced
only on calls to the supplied response function. Coordinate cuts skip it. -/
noncomputable section
open Finset Real
namespace FixedPoint.EAH.Forward
open Ellipsoid

variable {I M H : Type} [Fintype I] [Nonempty I] [DecidableEq I]
  {P : Box I} {U : Rows I M} {ζ ν R : ℝ}
  (hv : 0 < ν) (hr : 0 < R)

abbrev Answer (q l f c d m : ℕ) (P : Box I) (U : Rows I M) (ζ : ℝ) (H : Type) :=
  ∀ x, P.inside x → Paid q l f c d m (H ⊕ {m // U.u m x ≤ ζ})

abbrev Early (U : Rows I M) (ζ : ℝ) (H : Type) :=
  H ⊕ {m // U.c m ≤ ζ ∧ ∀ i, U.g m i = 0}

structure Cut (P : Box I) (U : Rows I M) (ζ : ℝ) (s : Shape I) where
  t : Shape I
  row : Option M
  legal : NextCut (central hv hr) P U ζ s t row

variable {q l f c d m : ℕ} (e : Level) (valid : ∀ i, P.lo i ≤ P.hi i) (ger : Answer q l f c d m P U ζ H)

def dispatch (s : Shape I) : Paid q l f c d m (Early U ζ H ⊕ Cut hv hr P U ζ s) := by
  classical
  let c := s.c
  have hp := Box.proj_mem valid c
  by_cases close : near ν c (P.project c)
  · refine (ger _ hp).map ?_
    rintro (found|⟨m,hm⟩)
    · exact .inl (.inl found)
    by_cases hn : ∃ i, U.g m i ≠ 0
    case neg =>
      push_neg at hn
      exact .inl (.inr ⟨m,by simpa [Rows.u,hn] using hm,hn⟩)
    have h := advance_spec s (U.g m) hn
    rw [← Dense.cut_eq] at h
    refine .inr ⟨(Dense.cut s (U.g m)).val,some m,h.1,fun _ _ ms stored => ?_⟩
    obtain ⟨k,hk⟩ := stored m rfl
    refine ⟨c, Or.inr (Or.inr ⟨k,P.project c,hp,close,?_,?_⟩)⟩
    · change U.u (ms k) _ ≤ _
      rwa [hk]
    · intro y hy hh
      apply h.2 y hy
      change U.u (ms k) c ≤ U.u (ms k) y at hh
      rw [hk, Rows.u, Rows.u, add_le_add_iff_left] at hh
      exact hh
  · refine .free ?_
    let side := fun i => c i + ν ≤ P.lo i ∨ P.hi i + ν ≤ c i
    have outside : ∃ i, side i := by
      obtain ⟨i,h|h⟩ := Box.far hv close
      · exact ⟨i,Or.inl (h P.lo (fun j => ⟨le_rfl,valid j⟩))⟩
      · exact ⟨i,Or.inr (h P.hi (fun j => ⟨valid j,le_rfl⟩))⟩
    let j := Scan.first side outside
    let i := j.val
    by_cases low : c i + ν ≤ P.lo i
    · let g := fun a => if a = i then (1:ℝ) else 0
      have h := advance_spec s g ⟨i,by simp [g]⟩
      rw [← Dense.cut_eq] at h
      refine .inr ⟨(Dense.cut s g).val,none,h.1,fun _ _ _ _ => ⟨c, Or.inl ⟨i,?_,?_⟩⟩⟩
      · exact fun x hx => low.trans (hx i).1
      · intro y hy hi
        exact h.2 y hy (by simpa [g,dotProduct,ite_mul] using hi)
    · let g := fun a => if a = i then (-1:ℝ) else 0
      have h := advance_spec s g ⟨i,by simp [g]⟩
      have high : P.hi i + ν ≤ c i := Or.resolve_left j.property low
      rw [← Dense.cut_eq] at h
      refine .inr ⟨(Dense.cut s g).val,none,h.1,fun _ _ _ _ => ⟨c, Or.inr (Or.inl ⟨i,?_,?_⟩)⟩⟩
      · exact fun x hx => (add_le_add (hx i).2 le_rfl).trans high
      · intro y hy hi
        exact h.2 y hy (by simpa [g,dotProduct,ite_mul] using hi)

def step (s : Shape I) :
    Paid q l (f+e.inner) (c+e.outer) d m (Early U ζ H ⊕ Cut hv hr P U ζ s) :=
  (dispatch hv hr valid ger s).visit e fun
    | .inl (.inl _) => .hit
    | .inl (.inr _) => .flat
    | .inr z => if z.row.isSome then .normal else .wall

structure Tape (P : Box I) (U : Rows I M) (ζ : ℝ) (n : ℕ) where
  s : ℕ → Shape I
  m : ℕ → Option M
  init : s 0 = (central hv hr).start
  legal : ∀ i < n, NextCut (central hv hr) P U ζ (s i) (s (i+1)) (m i)

def run : (n : ℕ) → Paid (n*q) (n*l) (n*(f+e.inner)) (n*(c+e.outer)) d m (Early U ζ H ⊕ Tape hv hr P U ζ n)
  | 0 => .free (.inr ⟨fun _ => (central hv hr).start,fun _ => none,rfl,by simp⟩)
  | n+1 => by
    simp only [Nat.succ_mul]
    refine (run n).bind ?_
    rintro (e|z)
    · exact .free (.inl e)
    refine (step hv hr e valid ger (z.s n)).map ?_
    rintro (e|⟨t,b,hb⟩)
    · exact .inl e
    refine .inr ⟨fun i => if i = n+1 then t else z.s i, fun i => if i = n then b else z.m i,
      by simp [z.init], ?_⟩
    intro i hi
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|h'
    · simpa using hb
    · simpa [h'.ne,hi.ne] using z.legal i h'

structure Result (P : Box I) (U : Rows I M) (ζ : ℝ) (N : ℕ) where
  ms : Fin N → M
  μ : Law (Fin N)
  sparse : Fintype.card μ.Support ≤ Fintype.card I + 1
  recovered : Recovered ζ μ (fun i (x : {b // P.inside b}) => U.u (ms i) x.val)

def fill (hdim : Fintype.card I ≤ d) (hrows : cutBudget (Fintype.card I) R ν ≤ m)
    (O : Oracle) (bounded : ∀ i, -2 ≤ P.lo i ∧ P.hi i ≤ 2)
    (hv1 : ν ≤ 1) (rad : 9*(Fintype.card I:ℝ) ≤ R^2) (gap : 2*Fintype.card I*ν ≤ ζ/2)
    (z : Tape hv hr P U ζ (cutBudget (Fintype.card I) R ν)) :
    Paid 0 (1+cutBudget (Fintype.card I) R ν) 0 0 d m
      (Result P U ζ (cutBudget (Fintype.card I) R ν)) := by
  classical
  let C : Central I (Shape I) ν R := central hv hr
  let N := cutBudget (Fintype.card I) R ν
  let s := z.s
  let m := z.m
  have tr : ∀ (A : Type) [Fintype A] (ms : A → M),
      (∀ i < N, ∀ a, m i = some a → ∃ k, ms k = a) → Nonempty (Trace P (U.pull ms) ζ ν R) := by
    intro A _ ms stored
    refine ⟨⟨fun n => C.body (s n), fun n => C.vol (s n), ?_, ?_,
      fun n => C.lower (s n), fun i hi => (z.legal i hi).2 A ms (stored i hi),
      fun i hi => (z.legal i hi).1⟩⟩
    · dsimp only [s]; rw [z.init]; exact initial_cube C hv1 rad bounded
    · dsimp only [s]; rw [z.init]; exact C.vol_init
  have anyRow : ∃ i : Fin N, (m i.val).isSome = true := by
    by_contra! hn
    obtain ⟨ht⟩ := tr Empty Empty.elim fun i hi a ha =>
      False.elim (by have h := hn ⟨i,hi⟩;simp [ha] at h)
    exact no_hope hr hv gap ht P.lo (fun i => ⟨le_rfl,valid i⟩) (fun a => a.elim)
  let i := Scan.first (fun i : Fin N => (m i.val).isSome = true) anyRow
  let m₀ := (m i.val.val).get i.property
  let ms := fun i : Fin N => (m i.val).getD m₀
  letI : NeZero N := ⟨Nat.succ_ne_zero _⟩
  refine ((Paid.recover O P (U.pull ms) valid hdim
    (by rw [Fintype.card_fin];exact hrows)).resize rfl (by rw [Fintype.card_fin]) rfl rfl le_rfl le_rfl).map ?_
  intro lp
  refine ⟨ms,lp.μ,lp.sparse,?_⟩
  obtain ⟨ht⟩ := tr _ ms fun i hi a ha => ⟨⟨i,hi⟩,by simp [ms,ha]⟩
  exact .cuts hr hv gap ht lp id (fun _ => rfl) (fun x => ⟨x.val,x.property,fun _ _ => rfl⟩)

def solve (hdim : Fintype.card I ≤ d) (hrows : calls (Fintype.card I) ζ ≤ m)
    (O : Oracle) (hζ : 0 < ζ) (hz : ζ ≤ 1)
    (bounded : ∀ i, -2 ≤ P.lo i ∧ P.hi i ≤ 2) :
    Paid (calls (Fintype.card I) ζ*q)
      (calls (Fintype.card I) ζ*l+(1+calls (Fintype.card I) ζ))
      (calls (Fintype.card I) ζ*(f+e.inner)) (calls (Fintype.card I) ζ*(c+e.outer)) d m
      (H ⊕ Result P U ζ (calls (Fintype.card I) ζ)) := by
  classical
  let n := Fintype.card I
  have hd : 1 ≤ (n:ℝ) := by exact_mod_cast Fintype.card_pos (α := I)
  have hd' : 0 < (n:ℝ) := by linarith
  have hv : 0 < tolerance n ζ := by unfold tolerance;positivity
  have hr : 0 < radius n := by unfold radius;positivity
  refine (run hv hr e valid ger (calls n ζ)).thenLP ?_
  rintro ((found|⟨m,hc,hg⟩)|z)
  · exact .free (.inl found)
  · refine .free ?_
    let k : Fin (calls n ζ) := ⟨0,Nat.zero_lt_succ _⟩
    let μ : Law (Fin (calls n ζ)) := ⟨fun i => if i = k then 1 else 0,
      fun _ => by dsimp only;split <;> norm_num,by simp⟩
    refine .inr ⟨fun _ => m,μ,?_,.immediate k (by simp [Law.avg,μ]) ?_⟩
    · have hi : Function.Injective (fun _ : {a // 0 < μ.w a} => ()) := by
        intro i j _
        have h₁ : i.val = k := by by_contra h; simpa [μ,h] using i.property
        have h₂ : j.val = k := by by_contra h; simpa [μ,h] using j.property
        exact Subtype.ext (h₁.trans h₂.symm)
      exact (Fintype.card_le_of_injective _ hi).trans (by simp)
    · intro x; simpa [Rows.u,hg] using hc
  · have hv1 : tolerance n ζ ≤ 1 := by
      rw [tolerance,div_le_iff₀ (by positivity)];linarith
    exact (fill hv hr valid hdim hrows O bounded hv1 (radius_exact _).symm.le
      (gap_exact Fintype.card_pos ζ).le z).map Sum.inr

end FixedPoint.EAH.Forward
