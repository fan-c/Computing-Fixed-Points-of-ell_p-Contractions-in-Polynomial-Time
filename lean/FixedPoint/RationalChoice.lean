import FixedPoint.RationalResponse

noncomputable section
open Finset
namespace FixedPoint.RatGame.View
open EAH
open Draft (Shape)
variable {J : Type} [Fintype J] [Nonempty J] [DecidableEq J]
  {P : Data J} (s : Scale (P.p-1) P.z) {b : State J} (w : View b)

structure Ticket where
  A : Type
  [finite : Fintype A]
  label : Hyp J
  μ : Law A
  k : A → J → Fin s.N
  t : ∀ i, w.Witness s (k i)
  small : Fintype.card A ≤ dim s+2
  optimal : ∀ q, (w.block s label).inside q →
    μ.avg (fun i => pairing (t i).c (w.value s q) + 8*D (t i).c (w.mean s)) ≤ 2*P.fee

attribute [instance] Ticket.finite

def axisSlope (t : w.Move s) (i : Coord s) :=
  w.slope s t.info.c i.1 i.2.1 i.2.2

def payoff (t : w.Move s) (q : Coord s → ℝ) :=
  pairing t.info.c (w.value s q) + 8*D t.info.c (w.mean s)

omit [DecidableEq J] [Nonempty J] in
theorem expand (t : w.Move s) (q : Coord s → ℝ) :
    w.payoff s t q = (∑ i, w.axisSlope s t i*q i) + 8*D t.info.c (w.mean s) := by
  rw [payoff,Fintype.sum_prod_type]
  apply congrArg (· + 8*D t.info.c (w.mean s))
  symm
  apply sum_congr rfl
  intro j _
  rw [Fintype.sum_prod_type]
  exact w.along s t.info.c j q

def select (z : w.Played s) : w.Ticket s := by
  classical
  let ms := fun i : z.μ.Support => z.ms i.val
  let label := fun i => (ms i).label
  let π := z.μ.onSupport.marginal label
  let laws := z.μ.onSupport.given label
  let g := fun i => w.axisSlope s (ms i)
  let corner := fun l => (w.block s l).corner (fun a => (laws l).avg (fun i => g i a))
  let x : Key s → ℝ := fun i => corner i.1 i.2
  have hx : (w.box s).inside x := fun i =>
    (w.block s i.1).corner_mem (fun a => (w.limits s _ a).2.1) _ i.2
  let cost := fun l => (laws l).avg (fun i => w.payoff s (ms i) (corner l))
  have he : π.avg cost ≤ 2*P.fee := by
    have a := (z.μ.sum_support (fun i => (w.rows s).u (z.ms i) x)).le.trans (z.bound x hx)
    have e := z.μ.onSupport.factor label
      (fun p => w.payoff s (ms p.2) (corner p.1))
    rw [joint_avg] at e
    apply le_trans (le_of_eq e) _
    apply le_trans _ a
    apply z.μ.onSupport.mono
    intro i
    rw [utility]
    exact le_rfl
  let pick := One.Machine.minimum π.onSupport (fun l => cost l.val)
  let l := pick.val.val
  have choice : cost l ≤ 2*P.fee := by
    obtain ⟨i,hi,h⟩ := π.exists_le cost
    exact (pick.property ⟨i,hi⟩).trans (h.trans he)
  let μ := laws l
  have small : Fintype.card μ.Support ≤ Fintype.card z.μ.Support :=
    Fintype.card_le_of_injective Subtype.val Subtype.val_injective
  refine ⟨μ.Support,l,μ.onSupport,fun i => (ms i.val).index,fun i => (ms i.val).info,
    small.trans z.sparse,fun q hq => ?_⟩
  have u := (w.block s l).maximum μ g q hq
  have r : μ.avg (fun i => w.payoff s (ms i) q) ≤ cost l := by
    unfold cost
    simp only [expand,Law.add]
    exact add_le_add u le_rfl
  exact (μ.sum_support (fun i => w.payoff s (ms i) q)).le.trans (r.trans choice)

def error (j : J) (e : s.Edge) (t : ℝ) := w.height s j e * flag ((w.C s j e).mem t)

omit [Nonempty J] [DecidableEq J] in
theorem approx (y : J → ℝ) (hy : InCube y) (j : J) (e : s.Edge) :
    |V (P.p-1) (y j-w.v s j e)-w.value s (w.coeff s y) j e| ≤ P.z+w.error s j e (y j) := by
  let L := w.C s j e
  let z := w.u s j e
  have h : w.value s (w.coeff s y) j e = Shape.dot (s.shape.φI L z) (s.shape.psi L (y j)) := rfl
  rw [h,error]
  by_cases hu : L.mem (y j)
  · have u : s.shape.psi L (y j) = fun _ => 0 := by funext i;rw [Shape.psi,if_pos hu]
    rw [flag_yes hu,mul_one,u]
    simp only [Shape.dot,mul_zero,sum_const_zero,sub_zero,abs_V]
    have hx : L.mem (w.v s j e) := (w.site s j e) ▸ s.shape.in_cellI L z
    have sz : |y j-w.v s j e| ≤ L.b-L.a := by
      rw [abs_le];constructor <;> linarith [hx.1,hx.2,hu.1,hu.2]
    apply (Real.rpow_le_rpow (abs_nonneg _) sz s.shape.hr.le).trans
    have d : L.b-L.a ∈ Set.Icc (0:ℝ) 1 :=
      ⟨sub_nonneg.mpr L.lt.le,by linarith [L.lo,L.hi]⟩
    rcases le_total (L.b-L.a) s.t with k|k
    · have f := (Real.rpow_le_rpow d.1 k s.shape.hr.le).trans s.tiny
      exact f.trans ((half_le_self s.shape.hz.le).trans
        (le_add_of_nonneg_right (le_max_right _ _)))
    · have r := (envelope s.shape.hr s.m d).2.2 (s.dyadic ▸ k)
      exact r.trans (sub_le_iff_le_add'.mp (le_max_left _ _))
  · rw [flag_no hu,mul_zero,add_zero,← w.site s j e]
    exact s.shape.accurateI L z (hy j) hu

end FixedPoint.RatGame.View
