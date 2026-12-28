import FixedPoint.RationalMesh

noncomputable section
open Finset Real
namespace FixedPoint.RatGame
open EAH
open Draft (Shape)
variable {J : Type} [Fintype J] [Nonempty J] [DecidableEq J]
  {P : Data J} (s : Scale (P.p-1) P.z) {b : State J}

structure View (b : State J) where
  axis : J → Profile
  valid : ∀ j, (axis j).Models b j

namespace View
variable (w : View b)

abbrev Coord := J × s.Mark × s.shape.Key
abbrev Key := Hyp J × Coord s
def dim := Fintype.card (Key s)
def steps := calls (dim s) P.fee

def v (j : J) := s.edge (w.valid j)
def m (j : J) := Scale.median (w.valid j)
def piece (j : J) := s.span (w.valid j)
def tag (j : J) (e : s.Edge) := (s.label (w.valid j) (w.v s j e) (s.inside (w.valid j) e)).val
def C (j : J) (e : s.Edge) := w.piece s j (w.tag s j e)
def u (j : J) (e : s.Edge) := (s.shape.encodeI (w.C s j e) (w.v s j e)
  (s.label (w.valid j) (w.v s j e) (s.inside (w.valid j) e)).property).val
def φ (j : J) (e : s.Edge) := s.shape.φI (w.C s j e) (w.u s j e)
def coeff (y : J → ℝ) (i : Coord s) := s.shape.psi (w.piece s i.1 i.2.1) (y i.1) i.2.2
def value (q : Coord s → ℝ) (j : J) (e : s.Edge) :=
  Shape.dot (w.φ s j e) (fun k => q (j,w.tag s j e,k))

def gap (j : J) (i : s.Mark) :=
  let L := w.piece s j i
  max (L.a-w.m j) (w.m j-L.b)
def scale (j : J) (i : s.Mark) := (if P.p-1 = (⌊P.p-1⌋₊:ℝ) then (1/2:ℝ) else 9/16)*pw (P.p-1) s.m (w.gap s j i)
def alpha (j : J) (e : s.Edge) := w.scale s j (w.tag s j e)
def height (j : J) (e : s.Edge) := max (pw (P.p-1) s.m ((w.C s j e).b-(w.C s j e).a)-P.z) 0
def mean (j : J) (e : s.Edge) :=
  ((w.axis j).read (w.C s j e).b - (w.axis j).read (w.C s j e).a)*w.height s j e

omit [Nonempty J] [DecidableEq J] in
theorem site (j : J) (e : s.Edge) : s.shape.xI (w.C s j e) (w.u s j e) = w.v s j e :=
  (s.shape.encodeI _ _ _).property

omit [Nonempty J] [DecidableEq J] in
theorem separate (j : J) (i : s.Mark) :
    (w.piece s j i).b ≤ w.m j ∨ w.m j ≤ (w.piece s j i).a :=
  (s.refined (w.valid j) i).1

omit [Nonempty J] [DecidableEq J] in
theorem size (j : J) (i : s.Mark) : 0 ≤ w.gap s j i ∧ w.gap s j i ≤ 1 := by
  have hm : w.m j ∈ Set.Icc (0:ℝ) 1 := (w.valid j).median.property.1
  let hc := w.piece s j i
  unfold gap
  dsimp only
  constructor
  · rcases w.separate s j i with h|h
    · exact (sub_nonneg.mpr h).trans (le_max_right _ _)
    · exact (sub_nonneg.mpr h).trans (le_max_left _ _)
  · exact max_le (by linarith [hc.lt,hc.hi,hm.1]) (by linarith [hc.lo,hc.lt,hm.2])

omit [Nonempty J] [DecidableEq J] in
theorem alpha_bound (j : J) (i : s.Mark) :
    w.scale s j i ≤ 2/3*(w.gap s j i)^(P.p-1) := by
  have a := (envelope s.shape.hr s.m (w.size s j i)).2.1
  unfold scale
  split <;> linarith [Real.rpow_nonneg (w.size s j i).1 (P.p-1)]

omit [Nonempty J] [DecidableEq J] in
theorem range_scale (j : J) (i : s.Mark) :
    0 ≤ w.scale s j i ∧ w.scale s j i ≤ 2/3 := by
  obtain ⟨h,t⟩ := w.size s j i
  unfold scale
  exact ⟨mul_nonneg (by split <;> norm_num) (envelope s.shape.hr s.m (w.size s j i)).1,
    (w.alpha_bound s j i).trans (mul_le_of_le_one_right (by norm_num)
      (rpow_le_one h t s.shape.hr.le))⟩

omit [Nonempty J] [DecidableEq J] in
theorem mean_bound (j : J) (e : s.Edge) :
    w.mean s j e ≤ 2*s.ρ^P.p*w.alpha s j e := by
  rw [mean,(w.valid j).correct,(w.valid j).correct]
  let i := w.tag s j e
  let A := w.C s j e
  let m := b.cdf j A.b-b.cdf j A.a
  let d := A.b-A.a
  have hm : 0 ≤ m := sub_nonneg.mpr (b.monotone j A.lt.le)
  have hd : d ∈ Set.Icc (0:ℝ) 1 := ⟨sub_nonneg.mpr A.lt.le,by unfold d;linarith [A.lo,A.hi]⟩
  have l := (s.refined (w.valid j) i).2
  rw [sub_add_cancel] at l
  change m*max (d^(P.p-1)-s.t^(P.p-1)) 0 ≤ s.ρ^P.p*(w.gap s j i)^(P.p-1) at l
  have g : w.height s j e ≤ 9/8*max (d^(P.p-1)-s.t^(P.p-1)) 0 := by
    change max (pw (P.p-1) s.m d-P.z) 0 ≤ _
    apply max_le
    · linarith [(envelope s.shape.hr s.m hd).2.1,s.tiny,s.shape.hz,
        le_max_left (d^(P.p-1)-s.t^(P.p-1)) 0]
    · exact mul_nonneg (by norm_num) (le_max_right _ _)
  rcases s.gap (w.valid j) i with small|far
  · have u := Real.rpow_le_rpow hd.1 (show d ≤ s.t from small) s.shape.hr.le
    rw [max_eq_right (sub_nonpos.mpr u),mul_zero] at g
    exact (mul_nonpos_of_nonneg_of_nonpos hm g).trans (mul_nonneg
      (mul_nonneg (by norm_num) (Real.rpow_nonneg s.small.le _)) (w.range_scale s j i).1)
  · have f := (envelope s.shape.hr s.m (w.size s j i)).2.2
      (s.dyadic ▸ (show s.t ≤ w.gap s j i from far))
    have u := mul_le_mul_of_nonneg_left f (Real.rpow_nonneg s.small.le P.p)
    change m*w.height s j e ≤ 2*s.ρ^P.p*w.scale s j i
    unfold scale
    split
    · next int =>
      have eq : pw (P.p-1) s.m d = d^(P.p-1) := by
        rw [pw,if_pos int]
        conv => rhs; rw [int,Real.rpow_natCast]
      have ge : w.height s j e ≤ max (d^(P.p-1)-s.t^(P.p-1)) 0 := by
        change max (pw (P.p-1) s.m d-P.z) 0 ≤ _
        rw [eq]
        exact max_le_max (by linarith [s.tiny,s.shape.hz]) le_rfl
      linarith [mul_le_mul_of_nonneg_left ge hm]
    · linarith [mul_le_mul_of_nonneg_left g hm]

def block (l : Hyp J) : Box (Coord s) where
  lo i := if i.1 = l.1 ∧ l.2 = true ∧ (w.piece s i.1 i.2.1).b < w.m i.1
    then w.scale s i.1 i.2.1 else -2
  hi i := if i.1 = l.1 ∧ l.2 = false ∧ w.m i.1 < (w.piece s i.1 i.2.1).a
    then -w.scale s i.1 i.2.1 else 2

def box : Box (Key s) where
  lo i := (w.block s i.1).lo i.2
  hi i := (w.block s i.1).hi i.2

omit [Nonempty J] in
theorem limits (l : Hyp J) (i : Coord s) :
    -2 ≤ (w.block s l).lo i ∧ (w.block s l).lo i ≤ (w.block s l).hi i ∧ (w.block s l).hi i ≤ 2 := by
  obtain ⟨p,q⟩ := w.range_scale s i.1 i.2.1
  simp only [block]
  split_ifs with u v v
  · simp_all
  all_goals exact ⟨by linarith,by linarith,by linarith⟩

omit [Nonempty J] in
theorem allowed (l : Hyp J) {y : J → ℝ} (hy : InCube y)
    (hs : side (w.m l.1) (y l.1) = l.2) :
    (w.block s l).inside (w.coeff s y) := by
  rintro ⟨j,i,k⟩
  let L := w.piece s j i
  let v := y j
  have ht : v ∈ Set.Icc (0:ℝ) 1 := hy j
  have norm := abs_le.mp (s.shape.psi_bound L ht k)
  simp only [block,coeff]
  constructor
  · split
    · next e =>
      have sy : w.m j < v := by
        have z : side (w.m j) (y j) = true := by rw [e.1,hs,e.2.1]
        exact of_decide_eq_true z
      have h : L.b < w.m j := e.2.2
      have far : ¬L.mem v := fun z => by linarith [z.2]
      have H := (signed s.shape L (σ := 1) ht far (by
        intro x hx; rw [V,if_pos (by linarith [hx.2] : 0 ≤ v-x),one_mul,
          abs_of_nonneg (rpow_nonneg (abs_nonneg _) _)]) k).2
      have below : w.gap s j i ≤ |v-s.shape.a L k.1| := by
        have a := (s.shape.anchor L k.1).2
        change max (L.a-w.m j) (w.m j-L.b) ≤ _
        apply max_le <;> linarith [L.lt,le_abs_self (v-s.shape.a L k.1)]
      rw [one_mul] at H
      exact ((w.alpha_bound s j i).trans (mul_le_mul_of_nonneg_left
        (rpow_le_rpow (w.size s j i).1 below s.shape.hr.le) (by norm_num : (0:ℝ) ≤ 2/3))).trans H
    · exact norm.1
  · split
    · next e =>
      have sy : v ≤ w.m j := by
        have z : side (w.m j) (y j) = false := by rw [e.1,hs,e.2.1]
        exact le_of_not_gt (of_decide_eq_false z)
      have h : w.m j < L.a := e.2.2
      have far : ¬L.mem v := fun z => by linarith [z.1]
      have H := (signed s.shape L (σ := -1) ht far (by
        intro x hx; rw [V,if_neg (by linarith [hx.1] : ¬0 ≤ v-x),abs_neg,
          abs_of_nonneg (rpow_nonneg (abs_nonneg _) _)];ring) k).2
      have below : w.gap s j i ≤ |v-s.shape.a L k.1| := by
        have a := (s.shape.anchor L k.1).1
        change max (L.a-w.m j) (w.m j-L.b) ≤ _
        apply max_le <;> linarith [L.lt,neg_le_abs (v-s.shape.a L k.1)]
      rw [neg_one_mul] at H
      have z := (((w.alpha_bound s j i).trans (mul_le_mul_of_nonneg_left
        (rpow_le_rpow (w.size s j i).1 below s.shape.hr.le) (by norm_num : (0:ℝ) ≤ 2/3))).trans H)
      simpa using neg_le_neg z
    · exact norm.2

omit [Nonempty J] in
theorem large (x : Key s → ℝ) (hx : (w.box s).inside x) (j : J) (e : s.Edge) :
    ∃ l, w.alpha s j e ≤ |w.value s (fun i => x (l,i)) j e| := by
  let i := w.tag s j e
  let L := w.C s j e
  by_cases p : L.b < w.m j
  · refine ⟨(j,true),le_trans ?_ (le_abs_self _)⟩
    have q := s.shape.forcedI L (w.u s j e) (fun k => x ((j,true),j,i,k))
      (σ := 1) (d := w.scale s j i) (by
        intro k
        rw [one_mul]
        have t := (hx ((j,true),j,i,k)).1
        have hp : (w.piece s j i).b < w.m j := p
        simpa [box,block,hp] using t)
    rw [one_mul] at q
    exact q
  by_cases q : w.m j < L.a
  · refine ⟨(j,false),le_trans ?_ (neg_le_abs _)⟩
    have t := s.shape.forcedI L (w.u s j e) (fun k => x ((j,false),j,i,k))
      (σ := -1) (d := w.scale s j i) (by
        intro k
        rw [neg_one_mul]
        have z := (hx ((j,false),j,i,k)).2
        have hq : w.m j < (w.piece s j i).a := q
        simpa [box,block,hq] using neg_le_neg z)
    rw [neg_one_mul] at t
    exact t
  have g : w.gap s j i = 0 := le_antisymm (max_le (sub_nonpos.mpr (le_of_not_gt q))
    (sub_nonpos.mpr (le_of_not_gt p))) (w.size s j i).1
  refine ⟨(j,true),?_⟩
  apply le_trans (w.alpha_bound s j i)
  rw [g,zero_rpow s.shape.hr.ne',mul_zero]
  exact abs_nonneg _

end View
end FixedPoint.RatGame
