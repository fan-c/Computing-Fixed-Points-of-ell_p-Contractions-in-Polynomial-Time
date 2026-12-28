import FixedPoint.RateArithmetic
import FixedPoint.StepCDF
import FixedPoint.ForwardGames

/-! Median by a single sorted sweep and one interpolation. The update
multiplies by an unnormalised factor, so its denominator is a ghost. -/
noncomputable section
open Finset
namespace FixedPoint
namespace Profile
variable {J : Type} {b : State J} {j : J} {p : Profile}

theorem ends_cdf (b : State J) (j : J) : b.cdf j 0 = 0 ∧ b.cdf j 1 = 1 := by
  constructor
  · apply sum_eq_zero
    intro i _
    apply (b.divide j i 0).2.2.1
    exact max_eq_left ((min_le_left _ _).trans (b.range j i).1)
  · refine Eq.trans ?_ (b.w j).total
    apply sum_congr rfl
    intro i _
    have z := (b.divide j i 1).2.2.2 (by
      change max (b.lo j i) (min 1 (b.hi j i)) = b.hi j i
      rw [min_eq_right (b.range j i).2.2,max_eq_right (b.range j i).2.1])
    exact (sub_eq_zero.mp z).symm

theorem Models.segment (h : p.Models b j) {k : ℕ} (hk : k < p.n) :
    ∃ c : ℝ, ∀ x, p.edge k ≤ x → x ≤ p.edge (k+1) →
    p.read x - p.read (p.edge k) = c * (x - p.edge k) := by
  obtain ⟨a,ha,sc⟩ := h.mass
  obtain ⟨hl,e,hr⟩ := p.interval hk
  refine ⟨p.weight k/a,fun x hx hy => ?_⟩
  have H (y : ℝ) (hu : 0 ≤ y) (hv : y ≤ 1) :
      p.primitive y - p.primitive 0 = a*p.read y := by
    rw [h.correct]
    simpa only [min_eq_left hv,min_eq_right hu] using sc y
  have d := p.increment hl (hy.trans hr) hx (d := p.weight k)
    (fun _ u v => (p.constant_on hk u (v.trans_le hy)).symm)
  rw [div_mul_eq_mul_div,eq_div_iff ha.ne']
  linear_combination -(H x (hl.trans hx) (hy.trans hr)) + H (p.edge k) hl (e.le.trans hr) + d

def Models.median (h : p.Models b j) :
    {x : ℝ // x ∈ Set.Icc (0:ℝ) 1 ∧ b.cdf j x = 1/2} := by
  let P := fun k : Fin p.n =>
    p.read (p.edge k.val) ≤ 1/2 ∧ 1/2 < p.read (p.edge (k.val+1))
  have ex : ∃ k, P k := by
    obtain ⟨a,c⟩ := ends_cdf b j
    obtain ⟨k,hk,l,r⟩ := first_crossing (n := p.n)
      (fun i => p.read (p.edge i) ≤ 1/2)
      (by dsimp only;rw [p.first_edge,h.correct,a];norm_num)
      (by dsimp only;rw [p.last_edge,h.correct,c];norm_num)
    exact ⟨⟨k,hk⟩,l,lt_of_not_ge r⟩
  let z := Scan.first P ex
  let k := z.val.val
  let u := p.edge k
  let v := p.edge (k+1)
  have hl : p.read u ≤ 1/2 := z.property.1
  have hr : 1/2 < p.read v := z.property.2
  have d : 0 < p.read v - p.read u := by linarith
  let t := (1/2-p.read u)/(p.read v-p.read u)
  have tl : 0 ≤ t := div_nonneg (by linarith) d.le
  have tr : t ≤ 1 := (div_le_one d).mpr (by linarith)
  have e : 0 ≤ u ∧ u < v ∧ v ≤ 1 := p.interval z.val.isLt
  let x := u+(v-u)*t
  have xl : u ≤ x := le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr e.2.1.le) tl)
  have xr : x ≤ v := by unfold x;nlinarith [e.2.1]
  refine ⟨x,⟨e.1.trans xl,xr.trans e.2.2⟩,?_⟩
  obtain ⟨c,form⟩ := h.segment z.val.isLt
  have fx : p.read x - p.read u = c*(x-u) := form x xl xr
  have fv : p.read v - p.read u = c*(v-u) := form v e.2.1.le le_rfl
  have tx : x-u = (v-u)*t := by unfold x;ring
  rw [← h.correct]
  rw [tx,← mul_assoc,← fv,show (p.read v-p.read u)*t = 1/2-p.read u from
    mul_div_cancel₀ _ d.ne'] at fx
  linarith

def initial : Profile := ⟨∅,fun _ => 1,fun _ _ _ => rfl⟩
end Profile

variable {J : Type} [Fintype J] [Nonempty J] [DecidableEq J]
    {P : Problem J} {b : State J} {n : ℕ}

structure Store (P : Problem J) (b : State J) (n : ℕ) where
  axis : J → Profile
  models : ∀ j, (axis j).Models b j
  size : ∀ j, (axis j).marks.card ≤ n*P.knots
  value : J → ℝ → Scalar ℝ
  exactValue : ∀ j x, (value j x).val = (axis j).f x
  valueCost : ∀ j x, (value j x).ops ≤
    n * (Round.rateCost (Fintype.card J) P.ne (P.outerDim+1) + 3)

namespace Store
def start (P : Problem J) : Store P P.start 0 where
  axis _ := Profile.initial
  models _ := by
    refine ⟨1,one_pos,fun i x _ => ?_⟩
    simp only [Profile.initial,one_mul]
    rfl
  size _ := by simp [Profile.initial]
  value _ _ := Scalar.reg 1
  exactValue _ _ := rfl
  valueCost _ _ := Nat.zero_le _

variable (t : Store P b n) (s : Stage P b) {B : Type} [Fintype B]
  (R : Round s.r.grid (Fin s.K.N) B) (l : Hyp J)

def push (j : J) : Profile where
  marks := (t.axis j).marks ∪ R.marks l j
  f x := (t.axis j).f x * (1 + R.rate l j x / 2)
  flat x y h := by
    rw [(t.axis j).flat x y (fun _ hz => h _ (mem_union_left _ hz)),
      R.on_marks l j (fun _ hz => h _ (mem_union_right _ hz))]

def multiply (j : J) (x : ℝ) :=
  (t.value j x).mul ((Scalar.reg 1).add ((R.reward l j x).div (Scalar.reg 2)))

omit [Nonempty J] [DecidableEq J] in
theorem multiply_eq (j : J) (x : ℝ) :
    (t.multiply s R l j x).val = (t.push s R l j).f x := by
  simp only [multiply,Scalar.mul,Scalar.add,Scalar.div,Scalar.reg,
    t.exactValue,R.reward_eq,push]

omit [Nonempty J] [DecidableEq J] in
theorem multiply_cost (small : Fintype.card B ≤ P.outerDim + 1) (j : J) (x : ℝ) :
    (t.multiply s R l j x).ops ≤
      (n+1) * (Round.rateCost (Fintype.card J) P.ne (P.outerDim+1) + 3) := by
  have e := Round.rate_mono (le_refl (Fintype.card J)) (le_refl P.ne) small
  have h := t.valueCost j x
  simp only [multiply,Scalar.mul,Scalar.add,Scalar.div,Scalar.reg,R.reward_ops,
    Fintype.card_fin,s.fine,Nat.succ_mul]
  omega

def append (small : Fintype.card B ≤ P.outerDim + 1)
    (cells : ∀ l i, ∃ k hk, (R.boxes l i).I = (s.r.frame.cell k hk).I ∧
      (R.boxes l i).fine = (s.r.frame.cell k hk).fine)
    (selected : 0 < R.π.w l ∧ R.score s.r.frame.labels l ≤ 2*P.ζ)
    (hn : ∀ j i, 0 ≤ R.R l j i) :
    let w' := fun j => (s.r.t.w j).step (R.R l j) (hn j)
    let h : s.Failure w' := .reply R small cells l selected (fun _ _ => rfl)
    Store P (s.r.after w' (s.failure h)) (n+1) := by
  refine ⟨t.push s R l,fun j => ?_,fun j => ?_,t.multiply s R l,
    t.multiply_eq s R l,t.multiply_cost s R l small⟩
  · obtain ⟨a,ha,form⟩ := t.models j
    have hf : b.form j (fun x => (t.axis j).f x / a) := by
      intro i x h
      rw [div_mul_eq_mul_div,form i x h,mul_div_cancel_left₀ _ ha.ne']
    obtain ⟨rep,⟨_,_,cuts⟩,med,coarse,fine⟩ := s.windows
    let z := 1+(s.r.t.w j).avg (R.R l j)/2
    have hz : 0 < z := by
      have := (s.r.t.w j).ge (hn j)
      unfold z
      positivity
    refine ⟨a*z,mul_pos ha hz,fun i x hi => ?_⟩
    change s.r.t.inter j i x at hi
    have hy : s.r.t.inter j i (s.r.a.u j i) := by
      rw [rep]
      dsimp [State.center,State.inter]
      constructor <;> linarith [hi.1,hi.2]
    have e : R.R l j i = R.rate l j x := by
      rw [R.rate_eq]
      apply R.same_rate l j (State.separated (med j).2 hy hi)
      · exact fun e => interior_window (coarse j e).1 hy hi
      · intro i'
        obtain ⟨k,hk,_,eq⟩ := cells l i'
        rw [eq]
        exact interior_window (fine k hk j).1 hy hi
    change (t.axis j).f x * (1+R.rate l j x/2) * (s.r.t.hi j i-s.r.t.lo j i) =
      a*z*((s.r.t.w j).w i * (1+R.R l j i/2)/z)
    rw [cuts.form hf i x hi,e]
    field_simp
  · have hm := R.count_marks l j
    rw [Fintype.card_fin] at hm
    rw [Nat.add_mul,one_mul]
    refine (card_union_le _ _).trans (Nat.add_le_add (t.size j) ?_)
    have he := s.fine
    unfold Problem.knots
    omega
end Store
end FixedPoint
