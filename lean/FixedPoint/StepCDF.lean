import FixedPoint.Headline
import FixedPoint.FiniteScans

/-! Exact integration from a finite set of knots and an unnormalised
step density. The reference mesh can contain arbitrarily many padding
intervals. No operation below enumerates it. -/
noncomputable section
open Finset
namespace FixedPoint

structure Profile where
  marks : Finset ℝ
  f : ℝ → ℝ
  flat : ∀ x y, sameOn marks x y → f x = f y

namespace Profile
variable (p : Profile)

def keys := insert (0:ℝ) (insert 1 (p.marks.filter (fun x => 0 ≤ x ∧ x ≤ 1)))
def n := p.keys.card - 1
def node (i : Fin p.keys.card) : ℝ := (p.keys.orderIsoOfFin rfl i).val
def edge (k : ℕ) := if h : k < p.keys.card then p.node ⟨k,h⟩ else 1

theorem size : p.n ≤ p.marks.card + 1 := by
  have h := card_insert_le (0:ℝ) (insert 1 (p.marks.filter (fun x => 0 ≤ x ∧ x ≤ 1)))
  have e := card_insert_le (1:ℝ) (p.marks.filter (fun x => 0 ≤ x ∧ x ≤ 1))
  have f := card_filter_le p.marks (fun x => 0 ≤ x ∧ x ≤ 1)
  unfold n keys
  omega

theorem nonempty : 0 < p.keys.card := card_pos.mpr ⟨0,by simp [keys]⟩

theorem index {x : ℝ} (h : x ∈ p.keys) : ∃ i, p.node i = x := by
  obtain ⟨i,hi⟩ := (p.keys.orderIsoOfFin rfl).surjective ⟨x,h⟩
  exact ⟨i,congrArg Subtype.val hi⟩

theorem ordered : StrictMono p.node :=
  fun _ _ h => (p.keys.orderIsoOfFin rfl).strictMono h

theorem bounds (i : Fin p.keys.card) : p.node i ∈ Set.Icc (0:ℝ) 1 := by
  have h : p.node i ∈ p.keys := (p.keys.orderIsoOfFin rfl i).property
  simp only [keys,mem_insert,mem_filter] at h
  rcases h with h|h|h
  · rw [h];exact ⟨le_rfl,zero_le_one⟩
  · rw [h];exact ⟨zero_le_one,le_rfl⟩
  · exact h.2

theorem last : p.n < p.keys.card := Nat.sub_lt p.nonempty Nat.one_pos

theorem first_edge : p.edge 0 = 0 := by
  obtain ⟨i,hi⟩ := p.index (x := 0) (by simp [keys])
  rw [edge,dif_pos p.nonempty]
  exact le_antisymm ((p.ordered.monotone (show (⟨0,p.nonempty⟩ : Fin p.keys.card) ≤ i
    from Nat.zero_le _)).trans_eq hi) (p.bounds _).1

theorem last_edge : p.edge p.n = 1 := by
  obtain ⟨i,hi⟩ := p.index (x := 1) (by simp [keys])
  rw [edge,dif_pos p.last]
  refine le_antisymm (p.bounds _).2 (hi.ge.trans (p.ordered.monotone ?_))
  change i.val ≤ p.keys.card-1
  omega

theorem interval {k : ℕ} (h : k < p.n) :
    0 ≤ p.edge k ∧ p.edge k < p.edge (k+1) ∧ p.edge (k+1) ≤ 1 := by
  rw [edge,dif_pos (h.trans p.last),edge,dif_pos (lt_of_le_of_lt h p.last)]
  exact ⟨(p.bounds _).1,p.ordered (show k < k+1 from Nat.lt_succ_self _),(p.bounds _).2⟩

def weight (k : ℕ) := p.f ((p.edge k+p.edge (k+1))/2)

theorem constant_on {k : ℕ} (h : k < p.n) {x : ℝ} (hl : p.edge k < x)
    (hr : x < p.edge (k+1)) : p.weight k = p.f x := by
  obtain ⟨ha,hb,hc⟩ := p.interval h
  apply p.flat
  intro z hz
  have split : z ≤ p.edge k ∨ p.edge (k+1) ≤ z := by
    by_contra! bad
    obtain ⟨i,hi⟩ := p.index (x := z) (by
      exact mem_insert_of_mem (mem_insert_of_mem (mem_filter.mpr
        ⟨hz,ha.trans bad.1.le,bad.2.le.trans hc⟩)))
    rw [edge,dif_pos (h.trans p.last),edge,dif_pos (lt_of_le_of_lt h p.last),← hi] at bad
    have h₁ : k < i.val := p.ordered.lt_iff_lt.mp bad.1
    have h₂ : i.val < k+1 := p.ordered.lt_iff_lt.mp bad.2
    omega
  unfold sameAt
  rcases split with le|ge
  · exact ⟨iff_of_true (by linarith) (by linarith),iff_of_false (by linarith) (by linarith)⟩
  · exact ⟨iff_of_false (by linarith) (by linarith),iff_of_true (by linarith) (by linarith)⟩

def clamp (a b x : ℝ) := max a (min x b)

def primitive (x : ℝ) :=
  ∑ k ∈ range p.n, p.weight k * clamp (p.edge k) (p.edge (k+1)) x

theorem overlap {a b u v : ℝ} (ab : a ≤ b) (uv : u ≤ v) :
    clamp a b v - clamp a b u = clamp u v b - clamp u v a := by
  simp only [clamp,max_def,min_def]
  split_ifs <;> linarith

theorem increment {u v d : ℝ} (hu : 0 ≤ u) (hv : v ≤ 1) (uv : u ≤ v)
    (flat : ∀ x, u < x → x < v → p.f x = d) :
    p.primitive v - p.primitive u = d*(v-u) := by
  have hh (k : ℕ) (hk : k ∈ range p.n) :
      p.weight k * clamp (p.edge k) (p.edge (k+1)) v -
      p.weight k * clamp (p.edge k) (p.edge (k+1)) u =
      d * (clamp u v (p.edge (k+1)) - clamp u v (p.edge k)) := by
    have h := mem_range.mp hk
    have e := (p.interval h).2.1
    rw [← mul_sub,overlap e.le uv]
    by_cases a : p.edge (k+1) ≤ u
    · rw [show clamp u v (p.edge (k+1)) = u from max_eq_left ((min_le_left _ _).trans a),
        show clamp u v (p.edge k) = u from max_eq_left ((min_le_left _ _).trans (e.le.trans a))]
      ring
    by_cases b : v ≤ p.edge k
    · simp [clamp,min_eq_right b,min_eq_right (b.trans e.le)]
    by_cases c : u = v
    · subst v;simp [clamp]
    let l := max u (p.edge k)
    let r := min v (p.edge (k+1))
    have lr : l < r := max_lt (lt_min (lt_of_le_of_ne uv c) (lt_of_not_ge a))
      (lt_min (lt_of_not_ge b) e)
    have xl := lt_of_le_of_lt (le_max_right u (p.edge k)) (show l < (l+r)/2 by linarith)
    have xr := lt_of_lt_of_le (show (l+r)/2 < r by linarith) (min_le_right v (p.edge (k+1)))
    rw [p.constant_on h xl xr,flat _ (by linarith [show u ≤ l from le_max_left _ _])
      (by linarith [show r ≤ v from min_le_left _ _])]
  unfold primitive
  rw [← sum_sub_distrib,sum_congr rfl hh,← mul_sum,
    sum_range_sub (fun i => clamp u v (p.edge i)),p.first_edge,p.last_edge]
  rw [clamp,clamp,min_eq_right hv,max_eq_right uv,min_eq_left (hu.trans uv),max_eq_left hu]

variable {J : Type} {b : State J} {j : J}

/-- The unknown scale and the fine mesh occur exclusively in proofs. -/
def Models (b : State J) (j : J) : Prop :=
  ∃ a : ℝ, 0 < a ∧ ∀ i x, b.inter j i x →
    p.f x * (b.hi j i-b.lo j i) = a*(b.w j).w i

variable {p}

theorem Models.mass (h : p.Models b j) :
    ∃ a : ℝ, 0 < a ∧ ∀ x : ℝ,
      p.primitive (min x 1)-p.primitive (min x 0) = a*b.cdf j x := by
  obtain ⟨a,ha,form⟩ := h
  refine ⟨a,ha,fun x => ?_⟩
  let F := fun k => p.primitive (min x ((b.m j).cut k))
  have he (i : Fin b.N) : a*b.leftMass j i x = F (i.val+1) - F i.val := by
    obtain ⟨hl,le,hr⟩ := b.range j i
    change _ = p.primitive (min x (b.hi j i)) - p.primitive (min x (b.lo j i))
    rcases le.eq_or_lt with eq|lt
    · rw [eq,sub_self,State.leftMass,b.zero j i eq,zero_mul,mul_zero]
    by_cases e : x ≤ b.lo j i
    · have hm : (b.m j).middle x i.val = b.lo j i := max_eq_left ((min_le_left _ _).trans e)
      rw [min_eq_left e,min_eq_left (e.trans le),sub_self,(b.divide j i x).2.2.1 hm,mul_zero]
    have l := le_of_not_ge e
    let d := (b.w j).w i / (b.hi j i-b.lo j i)
    have hd : (b.w j).w i = d*(b.hi j i-b.lo j i) := (div_mul_cancel₀ _ (sub_pos.mpr lt).ne').symm
    have hv := le_min l le
    rw [b.left_integral j i hd,min_eq_right l,max_eq_right hv,
      p.increment hl ((min_le_right _ _).trans hr) hv (d := a*d) ?_,mul_assoc]
    intro y hy hy'
    exact mul_right_cancel₀ (sub_pos.mpr lt).ne'
      ((form i y ⟨hy,hy'.trans_le (min_le_right _ _)⟩).trans (by rw [mul_assoc,← hd]))
  rw [State.cdf,mul_sum,sum_congr rfl (fun i _ => he i),
    Fin.sum_univ_eq_sum_range (fun i => F (i+1)-F i),sum_range_sub]
  simp [F,(b.m j).finish,(b.m j).start]

/-- Read-only arrays of sorted boundaries and interval weights. The table
of weights is shared by all median and window requests in a pass. -/
def area (p : Profile) (x : ℝ) :=
  Scalar.sum (range p.n) fun k =>
    let c : Scalar ℝ := ⟨clamp (p.edge k) (p.edge (k+1)) x,2⟩
    (Scalar.reg (p.weight k)).mul c

def measure (p : Profile) (x : ℝ) :=
  let u : Scalar ℝ := ⟨min x 1,1⟩
  let v : Scalar ℝ := ⟨min x 0,1⟩
  ((u.bind p.area).sub (v.bind p.area)).div ((p.area 1).sub (p.area 0))

def read (p : Profile) (x : ℝ) := (p.measure x).val

theorem read_eq (p : Profile) (x : ℝ) :
    p.read x = (p.primitive (min x 1)-p.primitive (min x 0))/(p.primitive 1-p.primitive 0) := rfl

theorem read_ops (p : Profile) (x : ℝ) : (p.measure x).ops ≤ 16*(p.marks.card+1)+5 := by
  simp only [measure,area,Scalar.sum,Scalar.bind,Scalar.sub,Scalar.reg,Scalar.mul,Scalar.div,
    sum_const,card_range,smul_eq_mul]
  have h := p.size
  omega

theorem Models.correct (h : p.Models b j) (x : ℝ) : p.read x = b.cdf j x := by
  obtain ⟨a,ha,scale⟩ := h.mass
  have one : b.cdf j 1 = 1 := by
    refine Eq.trans ?_ (b.w j).total
    apply sum_congr rfl
    intro i _
    have z := (b.divide j i 1).2.2.2 (by
      change max (b.lo j i) (min 1 (b.hi j i)) = b.hi j i
      rw [min_eq_right (b.range j i).2.2,max_eq_right (b.range j i).2.1])
    exact (sub_eq_zero.mp z).symm
  have n := scale 1
  rw [min_self,min_eq_right zero_le_one,one,mul_one] at n
  rw [read_eq,scale,n,mul_div_cancel_left₀ _ ha.ne']

end Profile
end FixedPoint
