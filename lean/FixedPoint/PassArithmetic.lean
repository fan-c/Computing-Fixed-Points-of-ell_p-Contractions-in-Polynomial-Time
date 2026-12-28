import FixedPoint.Arrays

/-! Scalar implementations of the median pass, box scans and the
conditional probabilities used to score the recovered coarse law.
Each routine reads already materialized tables. -/
noncomputable section
open Finset
namespace FixedPoint
open Scalar EAH Ellipsoid

namespace Scalar
variable {I : Type} [Fintype I]

def screen (P : Box I) (ν : ℝ) (c g : I → ℝ) :=
  table fun i =>
    let x : Scalar ℝ := ⟨max (P.lo i) (min (P.hi i) (c i)),2⟩
    x.bind fun z =>
      let yes := ((reg (c i)).sub (reg z)).abs
      let low := (reg (c i)).add (reg ν)
      let high := (reg (P.hi i)).add (reg ν)
      (⟨(z,decide (yes.val ≤ ν),decide (low.val ≤ P.lo i),
        decide (high.val ≤ c i),decide (g i ≠ 0)),yes.ops+low.ops+high.ops+4⟩ :
        Scalar (ℝ × Bool × Bool × Bool × Bool))

theorem screen_spec (P : Box I) (ν : ℝ) (c g : I → ℝ) :
    let z := (screen P ν c g).val
    (fun i => (z i).1) = P.project c ∧
    ((∀ i, (z i).2.1 = true) ↔ near ν c (P.project c)) ∧
    (∀ i, (z i).2.2.1 = true ↔ c i + ν ≤ P.lo i) ∧
    (∀ i, (z i).2.2.2.1 = true ↔ P.hi i + ν ≤ c i) ∧
    ((∃ i, (z i).2.2.2.2 = true) ↔ ∃ i, g i ≠ 0) := by
  simp [screen,table,Scalar.bind,Scalar.abs,Scalar.add,Scalar.sub,reg,Box.project,near]
  rfl

theorem screen_ops (P : Box I) (ν : ℝ) (c g : I → ℝ) :
    (screen P ν c g).ops = Fintype.card I * 10 := by
  simp [screen,table,Scalar.bind,Scalar.abs,Scalar.add,Scalar.sub,reg,smul_eq_mul]

def positive (μ : Law I) := table fun i => (⟨decide (0 < μ.w i),1⟩ : Scalar Bool)

theorem positive_spec (μ : Law I) :
    (positive μ).ops = Fintype.card I ∧
    (∀ i, (positive μ).val i = true ↔ 0 < μ.w i) := by
  simp [positive,table]

variable {H : Type} [Fintype H] [DecidableEq H]

def condition (μ : Law I) (l : I → H) :=
  table fun h =>
    (table fun i => (⟨if h = l i then μ.w i else 0,1⟩ : Scalar ℝ)).bind fun part =>
    (Scalar.sum univ fun i => reg (part i)).bind fun m =>
    (table fun i => if 0 < m then (reg (part i)).div (reg m) else reg (μ.w i)).bind
      fun w => (⟨(m,w),Fintype.card I⟩ : Scalar (ℝ × (I → ℝ)))

theorem condition_eq (μ : Law I) (l : I → H) (h : H) :
    (condition μ l).val h = ((μ.marginal l).w h, (μ.given l h).w) := by
  by_cases k : 0 < (μ.marginal l).w h
  · rw [Law.given,dif_pos k]
    simp only [condition,Scalar.bind,table,Scalar.sum,reg,Law.marginal,Law.part] at k ⊢
    simp [k,Scalar.div]
  · rw [Law.given,dif_neg k]
    simp only [condition,Scalar.bind,table,Scalar.sum,reg,Law.marginal,Law.part] at k ⊢
    simp [k]

theorem condition_ops (μ : Law I) (l : I → H) :
    (condition μ l).ops ≤ Fintype.card H * (4*Fintype.card I) := by
  apply table_ops
  intro h
  simp only [Scalar.bind,table,Scalar.sum,reg,sum_const,card_univ,smul_eq_mul]
  split_ifs <;> simp [Scalar.div] <;> omega

end Scalar

namespace Profile
variable {J : Type} {b : State J} {j : J} {p : Profile}

def ends (p : Profile) := table fun k : Fin p.n =>
  (p.measure (p.edge k.val)).bind fun a =>
    (p.measure (p.edge (k.val+1))).bind fun c =>
      (⟨(a,c),2⟩ : Scalar (ℝ × ℝ))

def Models.locate (h : p.Models b j) : Scalar ℝ := by
  let f := p.ends.val
  let P := fun k : Fin p.n => (f k).1 ≤ 1/2 ∧ 1/2 < (f k).2
  have ex : ∃ k, P k := by
    obtain ⟨a,c⟩ := ends_cdf b j
    obtain ⟨k,hk,l,r⟩ := first_crossing (n := p.n)
      (fun i => p.read (p.edge i) ≤ 1/2)
      (by dsimp only;rw [p.first_edge,h.correct,a];norm_num)
      (by dsimp only;rw [p.last_edge,h.correct,c];norm_num)
    exact ⟨⟨k,hk⟩,l,lt_of_not_ge r⟩
  let i := (Scan.first P ex).val
  let u := reg (p.edge i.val)
  let v := reg (p.edge (i.val+1))
  let a := reg (f i).1
  let c := reg (f i).2
  let t := ((reg (1/2)).sub a).div (c.sub a)
  let x := u.add ((v.sub u).mul t)
  exact ⟨x.val,p.ends.ops+x.ops⟩

theorem Models.locate_eq (h : p.Models b j) : h.locate.val = h.median.val := rfl

theorem Models.locate_ops (h : p.Models b j) : h.locate.ops = p.ends.ops + 6 := rfl

end Profile

variable {J : Type} [Fintype J] {P : Problem J} {b : State J} {n : ℕ}

def Store.medians (m : Store P b n) := table fun j => (m.models j).locate

theorem Store.medians_ops (m : Store P b n) (h : n ≤ P.budget) :
    m.medians.ops ≤ 50*P.axes^3 := by
  have t : ∀ j, (m.models j).locate.ops ≤ 50*P.axes^2 := by
    intro j
    rw [Profile.Models.locate_ops]
    have r : (m.axis j).ends.ops ≤ Fintype.card (Fin (m.axis j).n)*(21*P.axes+(21*P.axes+2)) := by
      apply table_ops
      intro i
      exact Nat.add_le_add (m.cdf_slot h j _) (Nat.add_le_add_right (m.cdf_slot h j _) _)
    rw [Fintype.card_fin] at r
    have k := (m.axis j).size.trans (Nat.add_le_add_right
      ((m.size j).trans (Nat.mul_le_mul_right P.knots h)) 1 |>.trans P.extents.2.2.2.2.2)
    have a := P.extents.1
    have b' := Nat.mul_le_mul_right (21*P.axes+(21*P.axes+2)) k
    have c := Nat.mul_le_mul_right P.axes a
    nlinarith
  refine (table_ops t).trans ?_
  refine (Nat.mul_le_mul_right _ P.extents.2.1).trans_eq ?_
  ring

theorem Problem.screen_slot (P : Problem J) {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
    (h : Fintype.card I ≤ max P.nf P.outerDim)
    (B : Box I) (ν : ℝ) (e : Shape I) (v : I → ℝ) :
    let z := Scalar.screen B ν e.c v
    z.ops + 6*Fintype.card I ≤ 16*P.axes ∧ z.ops + (Dense.cut e v).ops ≤ P.cutWork := by
  dsimp only
  rw [screen_ops]
  have k := h.trans P.extents.2.2.2.2.1
  have b := (Dense.cut_ops e v).trans (Nat.mul_le_mul_left 32 (Nat.pow_le_pow_left k 3))
  have a : P.axes^1 ≤ P.axes^3 := pow_le_pow_right₀ P.extents.1 (by decide)
  rw [pow_one] at a
  unfold Problem.cutWork
  omega

theorem Store.post_slot [Nonempty J] [DecidableEq J] (m : Store P b n) (hn : n ≤ P.budget)
    {I : Type} [Fintype I] (μ : Law I) (l : μ.Support → Hyp J)
    (hi : Fintype.card I ≤ P.Nc) (hs : Fintype.card μ.Support ≤ P.outerDim+1) :
    m.medians.ops + (Scalar.positive μ).ops + (Scalar.condition μ.onSupport l).ops +
      16*P.axes^5 ≤ P.postWork := by
  have k := Stage.scale P
  have hk := hi.trans k.2.2.2.2.1
  have hs' := hs.trans k.2.2.2.2.2
  have h := Scalar.condition_ops μ.onSupport l
  have hl : Fintype.card (Hyp J) ≤ P.axes := by
    rw [Fintype.card_prod,Fintype.card_bool,mul_comm]
    exact P.extents.2.2.1
  have u := h.trans (Nat.mul_le_mul hl (Nat.mul_le_mul_left 4 hs'))
  have a := m.medians_ops hn
  rw [(Scalar.positive_spec μ).1,Problem.postWork]
  have hv : 2 ≤ P.axes := k.1
  have he := Nat.mul_le_mul_right (P.axes^3) (Nat.pow_le_pow_left hv 2)
  have hf := Nat.mul_le_mul_right (P.axes^2) hv
  have hg := Nat.mul_le_mul_right P.axes hv
  nlinarith

namespace Simplex
open Arrays
variable {A D : Type} [Fintype A] [Fintype D]

def objective (i : A) := table fun j => (⟨indicator i j,1⟩ : Scalar ℝ)

theorem objective_eq (i : A) : (objective i).val = indicator i ∧
    (objective i).ops = Fintype.card A := by
  simp [objective,table]

theorem mask_eq (μ : Law A) :
    (univ.filter (fun i => (Scalar.positive μ).val i = true)) = μ.supp := by
  ext i
  simp [Law.supp,(Scalar.positive_spec μ).2]

def prep (μ : Law A) (i : A) := (Scalar.positive μ).ops + (objective i).ops

def sweepPrep (L : Solver) (d : Data A D) :
    List A → {μ // d.valid μ} → ℕ
  | [], _ => 0
  | i :: t, μ =>
    let y := reduceAt L d i μ
    prep μ.val i + sweepPrep L d t ⟨y.val,y.property.1.1⟩

theorem sweep_setup (L : Solver) (d : Data A D) (l : List A) (μ : {μ // d.valid μ}) :
    sweepPrep L d l μ = l.length * (2*Fintype.card A) := by
  induction l generalizing μ with
  | nil => simp [sweepPrep]
  | cons i t ih =>
    rw [sweepPrep,ih,List.length_cons,Nat.succ_mul,prep,(Scalar.positive_spec μ.val).1,(objective_eq i).2]
    ring

theorem reduce_arrays (d : Data A D) (μ : Law A) (i : A) :
    prep μ i +
    (Assembly.assemble (Assembly.laws d μ.supp) (indicator i)).ops ≤
    Cost.matrix (Fintype.card A) (rows (Fintype.card A) (Fintype.card D)) := by
  let f := Assembly.laws d μ.supp
  have t : ∀ r, (f r).read.ops ≤ Fintype.card A := by
    intro r
    rcases r with _|_|_|(_|_) <;>
      simp [f,Assembly.laws,Assembly.Row.read,table,reg,Scalar.bind,Assembly.indicator]
  have u := table_ops t
  rw [prep,(Scalar.positive_spec μ).1,(objective_eq i).2]
  rw [law_size] at u
  simp only [Assembly.assemble,Scalar.bind,table,reg,sum_const_zero,add_zero,Cost.matrix] at u ⊢
  unfold f at u
  nlinarith

end Simplex

namespace One.Machine
variable {A : Type} [Fintype A]

def trimWeights (μ : Law A) (α : ℝ) :=
  (table fun i => (⟨if α ≤ μ.w i then μ.w i else 0,1⟩ : Scalar ℝ)).bind fun w =>
    (Scalar.sum univ fun i => reg (w i)).bind fun p =>
      table fun i => (reg (w i)).div (reg p)

theorem trim_eq (μ : Law A) {α : ℝ} (hp : 0 < α) (hs : (Fintype.card A:ℝ)*α ≤ 1/2) :
    (trimWeights μ α).val = (retain μ hp hs).val.w := rfl

theorem trim_ops (μ : Law A) (α : ℝ) : (trimWeights μ α).ops = 3*Fintype.card A := by
  simp [trimWeights,Scalar.bind,table,reg,Scalar.sum,Scalar.div]
  ring

def clippedTable (c : Cloud J) (ν : Law c.A) :=
  table fun i : ν.Support => table fun j => (reg (c.z i.val j)).clip

theorem clipped_eq (c : Cloud J) (ν : Law c.A) :
    (clippedTable c ν).val = (trimmed c ν).z := rfl

theorem clipped_ops (c : Cloud J) (ν : Law c.A) :
    (clippedTable c ν).ops = 2*Fintype.card J*Fintype.card ν.Support := by
  simp [clippedTable,table,reg,Scalar.clip,smul_eq_mul]
  ring

def countedScan (f : A → Scalar ℝ) : A → List A → Scalar A
  | a, [] => reg a
  | a, b :: l =>
    (branch (f b) (f a) (fun _ => reg b) (fun _ => reg a)).bind fun z => countedScan f z l

omit [Fintype A] in
theorem countedScan_spec (f : A → Scalar ℝ) {k : ℕ} (hf : ∀ i, (f i).ops ≤ k) (a : A) (l : List A) :
    (countedScan f a l).val = scan (fun i => (f i).val) a l ∧
    (countedScan f a l).ops ≤ l.length*(2*k+1) := by
  induction l generalizing a with
  | nil => simp [countedScan,scan,reg]
  | cons b l ih =>
    have h := ih (if (f b).val ≤ (f a).val then b else a)
    simp only [countedScan,Scalar.bind,branch,reg,scan,List.length_cons]
    rw [Nat.succ_mul]
    split <;> rename_i e
    · rw [if_pos e] at h
      exact ⟨h.1,by dsimp only;have := hf a;have := hf b;omega⟩
    · rw [if_neg e] at h
      exact ⟨h.1,by dsimp only;have := hf a;have := hf b;omega⟩

def selection (μ : Law A) (f : A → Scalar ℝ) : Scalar A := by
  let l := (univ : Finset A).toList
  have ne : l ≠ [] := by
    obtain ⟨i,_,_⟩ := μ.exists_le (fun _ => 0)
    have hi : i ∈ l := by simp [l]
    intro h
    simp [h] at hi
  exact countedScan f (l.head ne) l

theorem selection_spec (μ : Law A) (f : A → Scalar ℝ) {k : ℕ} (hf : ∀ i, (f i).ops ≤ k) :
    (selection μ f).val = (minimum μ (fun i => (f i).val)).val ∧
    (selection μ f).ops ≤ Fintype.card A*(2*k+1) := by
  unfold selection minimum
  dsimp only
  rw [← Finset.card_univ,← Finset.length_toList]
  apply countedScan_spec f hf

def extremes (c : Cloud J) :=
  table fun j =>
    (selection c.μ fun i => reg (c.z i j)).bind fun a =>
      (selection c.μ fun i => (reg 0).sub (reg (c.z i j))).bind fun b => reg (a,b)

theorem extremes_eq (c : Cloud J) (j : J) :
    (extremes c).val j = ((minimum c.μ (fun i => c.z i j)).val,
      (minimum c.μ (fun i => -c.z i j)).val) := by
  have lo := (selection_spec c.μ (fun i => reg (c.z i j)) (k := 0) (fun _ => le_rfl)).1
  have hi := (selection_spec c.μ (fun i => (reg 0).sub (reg (c.z i j))) (k := 1)
    (fun _ => le_rfl)).1
  simp only [extremes,table,Scalar.bind]
  rw [lo,hi]
  exact congrArg (fun f => ((minimum c.μ (fun i => c.z i j)).val,(minimum c.μ f).val))
    (show (fun i => ((reg 0).sub (reg (c.z i j))).val) = (fun i => -c.z i j)
      from funext fun i => zero_sub _)

theorem extremes_ops (c : Cloud J) :
    (extremes c).ops ≤ Fintype.card J*(4*Fintype.card c.A) := by
  apply table_ops
  intro j
  have lo := (selection_spec c.μ (fun i => reg (c.z i j)) (k := 0) (fun _ => le_rfl)).2
  have hi := (selection_spec c.μ (fun i => (reg 0).sub (reg (c.z i j))) (k := 1)
    (fun _ => le_rfl)).2
  dsimp only [Scalar.bind]
  change _ + (_ + 0) ≤ _
  omega

theorem signed_post (c : Cloud J) (ν : Law c.A) (α : ℝ) (est : ν.Support → ℝ)
    (small : Fintype.card c.A ≤ Fintype.card J+1) :
    (trimWeights c.μ α).ops + (Scalar.positive ν).ops + (clippedTable c ν).ops +
      (extremes (trimmed c ν)).ops + (selection ν.onSupport (fun i => reg (est i))).ops +
      16 ≤ post (Fintype.card J) := by
  have h : Fintype.card ν.Support ≤ Fintype.card J+1 :=
    (Fintype.card_subtype_le _).trans small
  have t := extremes_ops (trimmed c ν)
  change _ ≤ Fintype.card J*(4*Fintype.card ν.Support) at t
  have u := (selection_spec ν.onSupport (fun i => reg (est i)) (k := 0) (fun _ => le_rfl)).2
  rw [trim_ops,(Scalar.positive_spec ν).1,clipped_ops,post]
  have v := Nat.mul_le_mul_left (Fintype.card J) h
  nlinarith

end One.Machine
end FixedPoint
