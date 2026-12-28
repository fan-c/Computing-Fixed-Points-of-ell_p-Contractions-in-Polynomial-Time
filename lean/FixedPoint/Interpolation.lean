import FixedPoint.SimplexField

/-! Interpolated local feature evaluations. A location stores the
adjacent grid indices and an interpolation weight. A dyadic grid,
chosen once, avoids a large ceiling scan for individual cells. -/
noncomputable section
open Finset Real
namespace FixedPoint.Draft.Shape
variable {r ζ : ℝ} (s : Shape r ζ) (C : Span)

def N := 2^s.bits
theorem N_pos : 0 < s.N := by unfold N; positivity

def pitch := (C.b-C.a)/(s.N:ℝ)
def node (i : ℕ) := C.a + (min i s.N:ℕ)*s.pitch C

theorem steps : 0 < s.pitch C ∧ s.pitch C ≤ s.h ∧ s.node C 0 = C.a ∧ s.node C s.N = C.b := by
  have u : 0 < (s.N:ℝ) := by exact_mod_cast s.N_pos
  have v : 1 ≤ s.h*(s.N:ℝ) := by simpa only [N,Nat.cast_pow,Nat.cast_ofNat] using s.grid
  refine ⟨div_pos (sub_pos.mpr C.lt) u,(div_le_iff₀ u).mpr (by linarith [C.lo,C.hi]),
    by simp [node],?_⟩
  rw [node,min_self,pitch,mul_div_cancel₀ _ u.ne'];ring

theorem node_mem (i : ℕ) : C.mem (s.node C i) := by
  have h := s.steps C
  have z := mul_le_mul_of_nonneg_right
    (show ((min i s.N:ℕ):ℝ) ≤ s.N by exact_mod_cast min_le_right i s.N) h.1.le
  have e := h.2.2.2
  rw [node,min_self] at e
  unfold node
  exact ⟨le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) h.1.le),by linarith⟩

theorem adjacent {i : ℕ} (hi : i < s.N) :
    s.node C (i+1)-s.node C i = s.pitch C := by
  rw [node,node,min_eq_left hi,min_eq_left hi.le,Nat.cast_succ]
  ring

structure Site where
  i : ℕ
  t : ℝ
  limit : i < s.N
  unit : t ∈ Set.Icc (0:ℝ) 1

def x (u : s.Site) := mix u.t (s.node C u.i) (s.node C (u.i+1))
def φ₀ (i : ℕ) := s.vertex C (s.node C i) (s.node_mem C i)
def φ (u : s.Site) (a : s.Key) := mix u.t (s.φ₀ C u.i a) (s.φ₀ C (u.i+1) a)

theorem between (u : s.Site) :
    s.node C u.i ≤ s.x C u ∧ s.x C u ≤ s.node C (u.i+1) := by
  have z : s.node C u.i ≤ s.node C (u.i+1) := sub_nonneg.mp
    ((s.adjacent C u.limit).symm ▸ (s.steps C).1.le)
  unfold x mix
  constructor <;> nlinarith [u.unit.1,u.unit.2]

theorem in_cell (u : s.Site) : C.mem (s.x C u) :=
  ⟨(s.node_mem C _).1.trans (s.between C u).1,(s.between C u).2.trans (s.node_mem C _).2⟩

theorem barycentric (u : s.Site) :
    (∀ i, 0 ≤ s.φ C u i) ∧ ∑ i, s.φ C u i = 1 := by
  have h (i : ℕ) : (∀ a, 0 ≤ s.φ₀ C i a) ∧ ∑ a, s.φ₀ C i a = 1 :=
    s.vertex_simplex C _ (s.node_mem C i)
  refine ⟨fun i => add_nonneg (mul_nonneg (sub_nonneg.mpr u.unit.2) ((h _).1 i))
    (mul_nonneg u.unit.1 ((h _).1 i)),?_⟩
  simp only [φ,mix,sum_add_distrib,← mul_sum,(h _).2];ring

theorem entry (u : s.Site) (i : s.Key) : |s.φ C u i| ≤ 1 := by
  obtain ⟨a,b⟩ := s.barycentric C u
  rw [abs_of_nonneg (a i)]
  exact (single_le_sum (f := s.φ C u) (fun i _ => a i) (mem_univ i)).trans_eq b

theorem forced (u : s.Site) (v : s.Key → ℝ) {σ d : ℝ} (h : ∀ i, d ≤ σ*v i) :
    d ≤ σ*dot (s.φ C u) v := by
  have e := s.barycentric C u
  have z := sum_le_sum (s := univ) fun i _ => mul_le_mul_of_nonneg_left (h i) (e.1 i)
  rw [← sum_mul,e.2,one_mul] at z
  apply z.trans_eq
  rw [dot,mul_sum]
  exact sum_congr rfl fun _ _ => by ring

theorem linear (u : s.Site) (q : s.Key → ℝ) :
    dot (s.φ C u) q = mix u.t (dot (s.φ₀ C u.i) q) (dot (s.φ₀ C (u.i+1)) q) := by
  simp only [dot,φ,mix,add_mul,mul_assoc,sum_add_distrib,← mul_sum]

theorem accurate (u : s.Site) {v : ℝ} (hv : v ∈ Set.Icc (0:ℝ) 1) (ho : ¬C.mem v) :
    |V r (v-s.x C u) - dot (s.φ C u) (s.psi C v)| ≤ ζ := by
  rw [linear,abs_sub_comm]
  have a := s.between C u
  have z := s.adjacent C u.limit
  have w := (s.steps C).2.1
  refine (interpolated_error u.unit (s.vertex_error C _ (s.node_mem C u.i) hv ho)
    (s.vertex_error C _ (s.node_mem C (u.i+1)) hv ho)
    (s.nearby C hv ho (s.node_mem C _) (s.in_cell C u) ?_)
    (s.nearby C hv ho (s.node_mem C _) (s.in_cell C u) ?_)).trans (by linarith [s.hz])
  · rw [abs_of_nonpos (sub_nonpos.mpr a.1)];linarith [a.2]
  · rw [abs_of_nonneg (sub_nonneg.mpr a.2)];linarith [a.1]

def first : s.Site := ⟨0,0,s.N_pos,le_rfl,zero_le_one⟩
def last : s.Site := ⟨s.N-1,1,by have := s.N_pos;omega,zero_le_one,le_rfl⟩

theorem corners :
    s.x C s.first = C.a ∧ s.x C s.last = C.b ∧
    s.φ C s.first = s.φ₀ C 0 ∧ s.φ C s.last = s.φ₀ C s.N := by
  have e : s.N-1+1 = s.N := Nat.sub_add_cancel s.N_pos
  simp [x,first,last,mix,e,(s.steps C).2.2.1,(s.steps C).2.2.2]
  constructor <;> funext i <;> simp [φ,mix,e]

/-- One bounded grid search, used both to locate a specified endpoint
and to solve a GER. Its comparisons depend on a single vertex at a time. -/
def bracket (f : ℕ → ℝ) (p : 0 < f 0) (q : f s.N ≤ 0) :
    {u : s.Site // mix u.t (f u.i) (f (u.i+1)) = 0} := by
  let k := fun i => Scalar.reg (f i)
  let z := findRoot k s.bits s.N
  have h := findRoot_spec k (B := 0) (fun _ => le_rfl) s.bits s.N s.N_pos le_rfl p q
  exact ⟨⟨z.val.1,z.val.2,h.1,h.2.1⟩,h.2.2.1⟩

def encode (z : ℝ) (hz : C.mem z) : {u : s.Site // s.x C u = z} := by
  by_cases h : z ≤ C.a
  · exact ⟨s.first,(s.corners C).1.trans (le_antisymm hz.1 h)⟩
  let g := fun i => z - s.node C i
  let u := s.bracket g (by unfold g;rw [(s.steps C).2.2.1];linarith)
    (by unfold g;rw [(s.steps C).2.2.2];linarith [hz.2])
  refine ⟨u.val,?_⟩
  have e := u.property
  unfold x
  unfold g mix at e
  unfold mix
  linarith

def respond (q : s.Key → ℝ) : {u : s.Site //
    (s.x C u = C.a ∧ dot (s.φ C u) q ≤ 0) ∨
    (s.x C u = C.b ∧ 0 ≤ dot (s.φ C u) q) ∨ dot (s.φ C u) q = 0} := by
  let f := fun i => dot (s.φ₀ C i) q
  obtain ⟨a,b,c,d⟩ := s.corners C
  by_cases l : f 0 ≤ 0
  · exact ⟨s.first,Or.inl ⟨a,by rw [c];exact l⟩⟩
  by_cases h : 0 ≤ f s.N
  · exact ⟨s.last,Or.inr (Or.inl ⟨b,by rw [d];exact h⟩)⟩
  let u := s.bracket f (lt_of_not_ge l) (le_of_not_ge h)
  exact ⟨u.val,Or.inr (Or.inr ((s.linear C u.val q).trans u.property))⟩

end FixedPoint.Draft.Shape
