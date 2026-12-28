import FixedPoint.Interpolation

noncomputable section
open Finset Real
namespace FixedPoint.Draft.Shape

variable {r ζ : ℝ} (s : Shape r ζ) (C : Span)

/-- The cell-dependent mesh of page 3. Trailing indices repeat the last
nodeI, so binary search can keep the same power-of-two fuel on every cell. -/
def cells := ⌈(C.b-C.a)/s.h⌉₊

theorem positiveH : 0 < s.h := pos_of_mul_pos_left (zero_lt_one.trans_le s.grid) (by positivity)

theorem cell_count : 0 < s.cells C ∧ s.cells C ≤ s.N := by
  have v : 1 ≤ s.h*(s.N:ℝ) := by simpa only [N,Nat.cast_pow,Nat.cast_ofNat] using s.grid
  exact ⟨Nat.ceil_pos.mpr (div_pos (sub_pos.mpr C.lt) s.positiveH),
    Nat.ceil_le.mpr ((div_le_iff₀ s.positiveH).mpr (by linarith [C.lo,C.hi]))⟩

def pitchI := (C.b-C.a)/(s.cells C:ℝ)
def nodeI (i : ℕ) := C.a + (min i (s.cells C):ℕ)*s.pitchI C

theorem stepsI : 0 < s.pitchI C ∧ s.pitchI C ≤ s.h ∧ s.nodeI C 0 = C.a ∧ s.nodeI C s.N = C.b := by
  have u : 0 < (s.cells C:ℝ) := by exact_mod_cast (s.cell_count C).1
  have v := (div_le_iff₀ s.positiveH).mp (Nat.le_ceil ((C.b-C.a)/s.h))
  refine ⟨div_pos (sub_pos.mpr C.lt) u,(div_le_iff₀ u).mpr ?_,by simp [nodeI],?_⟩
  · rw [mul_comm];exact v
  rw [nodeI,min_eq_right (s.cell_count C).2,pitchI,mul_div_cancel₀ _ u.ne'];ring

theorem node_memI (i : ℕ) : C.mem (s.nodeI C i) := by
  have h := s.stepsI C
  have u := mul_le_mul_of_nonneg_right
    (show ((min i (s.cells C):ℕ):ℝ) ≤ s.cells C by exact_mod_cast min_le_right i (s.cells C)) h.1.le
  have e := h.2.2.2
  rw [nodeI,min_eq_right (s.cell_count C).2] at e
  unfold nodeI
  exact ⟨le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) h.1.le),by linarith⟩

theorem adjacentI (i : ℕ) :
    s.nodeI C i ≤ s.nodeI C (i+1) ∧ s.nodeI C (i+1)-s.nodeI C i ≤ s.pitchI C := by
  have a := (s.stepsI C).1
  rcases lt_or_ge i (s.cells C) with e|e
  · rw [nodeI,nodeI,min_eq_left e.le,min_eq_left e,Nat.cast_succ]
    constructor <;> linarith
  · rw [nodeI,nodeI,min_eq_right e,min_eq_right (by omega)]
    exact ⟨le_rfl,by linarith⟩

def xI (u : s.Site) := mix u.t (s.nodeI C u.i) (s.nodeI C (u.i+1))
def φ₀I (i : ℕ) := s.vertex C (s.nodeI C i) (s.node_memI C i)
def φI (u : s.Site) (a : s.Key) := mix u.t (s.φ₀I C u.i a) (s.φ₀I C (u.i+1) a)

theorem betweenI (u : s.Site) :
    s.nodeI C u.i ≤ s.xI C u ∧ s.xI C u ≤ s.nodeI C (u.i+1) := by
  have z : s.nodeI C u.i ≤ s.nodeI C (u.i+1) := (s.adjacentI C u.i).1
  unfold xI mix
  constructor <;> nlinarith [u.unit.1,u.unit.2]

theorem in_cellI (u : s.Site) : C.mem (s.xI C u) :=
  ⟨(s.node_memI C _).1.trans (s.betweenI C u).1,(s.betweenI C u).2.trans (s.node_memI C _).2⟩

theorem barycentricI (u : s.Site) :
    (∀ i, 0 ≤ s.φI C u i) ∧ ∑ i, s.φI C u i = 1 := by
  have h (i : ℕ) : (∀ a, 0 ≤ s.φ₀I C i a) ∧ ∑ a, s.φ₀I C i a = 1 :=
    s.vertex_simplex C _ (s.node_memI C i)
  refine ⟨fun i => add_nonneg (mul_nonneg (sub_nonneg.mpr u.unit.2) ((h _).1 i))
    (mul_nonneg u.unit.1 ((h _).1 i)),?_⟩
  simp only [φI,mix,sum_add_distrib,← mul_sum,(h _).2];ring

theorem entryI (u : s.Site) (i : s.Key) : |s.φI C u i| ≤ 1 := by
  obtain ⟨a,b⟩ := s.barycentricI C u
  rw [abs_of_nonneg (a i)]
  exact (single_le_sum (f := s.φI C u) (fun i _ => a i) (mem_univ i)).trans_eq b

theorem forcedI (u : s.Site) (v : s.Key → ℝ) {σ d : ℝ} (h : ∀ i, d ≤ σ*v i) :
    d ≤ σ*dot (s.φI C u) v := by
  have e := s.barycentricI C u
  have z := sum_le_sum (s := univ) fun i _ => mul_le_mul_of_nonneg_left (h i) (e.1 i)
  rw [← sum_mul,e.2,one_mul] at z
  apply z.trans_eq
  rw [dot,mul_sum]
  exact sum_congr rfl fun _ _ => by ring

theorem linearI (u : s.Site) (q : s.Key → ℝ) :
    dot (s.φI C u) q = mix u.t (dot (s.φ₀I C u.i) q) (dot (s.φ₀I C (u.i+1)) q) := by
  simp only [dot,φI,mix,add_mul,mul_assoc,sum_add_distrib,← mul_sum]

theorem accurateI (u : s.Site) {v : ℝ} (hv : v ∈ Set.Icc (0:ℝ) 1) (ho : ¬C.mem v) :
    |V r (v-s.xI C u) - dot (s.φI C u) (s.psi C v)| ≤ ζ := by
  rw [linearI,abs_sub_comm]
  have a := s.betweenI C u
  have z := (s.adjacentI C u.i).2
  have w := (s.stepsI C).2.1
  refine (interpolated_error u.unit (s.vertex_error C _ (s.node_memI C u.i) hv ho)
    (s.vertex_error C _ (s.node_memI C (u.i+1)) hv ho)
    (s.nearby C hv ho (s.node_memI C _) (s.in_cellI C u) ?_)
    (s.nearby C hv ho (s.node_memI C _) (s.in_cellI C u) ?_)).trans (by linarith [s.hz])
  · rw [abs_of_nonpos (sub_nonpos.mpr a.1)];linarith [a.2]
  · rw [abs_of_nonneg (sub_nonneg.mpr a.2)];linarith [a.1]

theorem cornersI :
    s.xI C s.first = C.a ∧ s.xI C s.last = C.b ∧
    s.φI C s.first = s.φ₀I C 0 ∧ s.φI C s.last = s.φ₀I C s.N := by
  have e : s.N-1+1 = s.N := Nat.sub_add_cancel s.N_pos
  simp [xI,first,last,mix,e,(s.stepsI C).2.2.1,(s.stepsI C).2.2.2]
  constructor <;> funext i <;> simp [φI,mix,e]

def encodeI (z : ℝ) (hz : C.mem z) : {u : s.Site // s.xI C u = z} := by
  by_cases h : z ≤ C.a
  · exact ⟨s.first,(s.cornersI C).1.trans (le_antisymm hz.1 h)⟩
  let g := fun i => z - s.nodeI C i
  let u := s.bracket g (by unfold g;rw [(s.stepsI C).2.2.1];linarith)
    (by unfold g;rw [(s.stepsI C).2.2.2];linarith [hz.2])
  refine ⟨u.val,?_⟩
  have e := u.property
  unfold xI
  unfold g mix at e
  unfold mix
  linarith

def respondI (q : s.Key → ℝ) : {u : s.Site //
    (s.xI C u = C.a ∧ dot (s.φI C u) q ≤ 0) ∨
    (s.xI C u = C.b ∧ 0 ≤ dot (s.φI C u) q) ∨ dot (s.φI C u) q = 0} := by
  let f := fun i => dot (s.φ₀I C i) q
  obtain ⟨a,b,c,d⟩ := s.cornersI C
  by_cases l : f 0 ≤ 0
  · exact ⟨s.first,Or.inl ⟨a,by rw [c];exact l⟩⟩
  by_cases h : 0 ≤ f s.N
  · exact ⟨s.last,Or.inr (Or.inl ⟨b,by rw [d];exact h⟩)⟩
  let u := s.bracket f (lt_of_not_ge l) (le_of_not_ge h)
  exact ⟨u.val,Or.inr (Or.inr ((s.linearI C u.val q).trans u.property))⟩

end FixedPoint.Draft.Shape
