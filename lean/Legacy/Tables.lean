import FixedPoint.Initialization

/-! Build labels from the bare splitter output. Select the least fitting
coarse interval and use the least representative on ties. The four
forward arrays below do not take a reference mesh or a law. -/
noncomputable section
open Finset
namespace FixedPoint.Tables
open Scalar Partition
open scoped Classical

def hit (C : Tile) (x : ℝ) : Scalar Prop :=
  let a := ((reg x).sub (reg C.c)).abs
  ⟨a.val ≤ C.h,a.ops+1⟩

def fits (c : Split.Bare 0 1) (x : ℝ) :=
  table fun i : Fin c.n => hit (c.tile i.val) x

def first (c : Split.Bare 0 1) (x : ℝ) (hx : x ∈ Set.Icc (0:ℝ) 1) : Scalar ℕ := by
  let a := fits c x
  let s := univ.filter a.val
  have h : s.Nonempty := by
    obtain ⟨i,hi,hf⟩ := c.cover hx
    exact ⟨⟨i,hi⟩,mem_filter.mpr ⟨mem_univ _,hf⟩⟩
  exact ⟨(s.min' h).val,a.ops⟩

theorem first_eq (c : Split.Bare 0 1) (x : ℝ) (hx : x ∈ Set.Icc (0:ℝ) 1) :
    (first c x hx).val = Nat.find (c.cover hx) := by
  let s := univ.filter (fits c x).val
  let i := Nat.find (c.cover hx)
  have h : i < c.n ∧ (c.tile i).fits x := Nat.find_spec (c.cover hx)
  have hi : (⟨i,h.1⟩ : Fin c.n) ∈ s := mem_filter.mpr ⟨mem_univ _,h.2⟩
  have he : s.Nonempty := ⟨_,hi⟩
  change (s.min' he).val = i
  apply le_antisymm
  · exact min'_le s _ hi
  · exact Nat.find_min' (c.cover hx) ⟨(s.min' he).isLt,(mem_filter.mp (min'_mem s he)).2⟩

theorem first_cost (c : Split.Bare 0 1) (x : ℝ) (hx : x ∈ Set.Icc (0:ℝ) 1) :
    (first c x hx).ops = c.n*3 := by
  change (fits c x).ops = _
  simp [fits,table,hit,reg,Scalar.sub,Scalar.abs,smul_eq_mul]

def equal (C D : Tile) : Scalar Prop :=
  ⟨C.c = D.c ∧ C.h = D.h ∧ (C.last ↔ D.last),3⟩

theorem equal_spec (C D : Tile) : (equal C D).val = (C = D) := by
  apply propext
  constructor
  · rcases C with ⟨c,h,a,b,l⟩
    rcases D with ⟨d,k,x,y,u⟩
    rintro ⟨rfl,rfl,e⟩
    have t : l = u := propext e
    cases t
    rfl
  · rintro rfl
    exact ⟨rfl,rfl,Iff.rfl⟩

def lookup {n : ℕ} (hn : 0 < n) (f : Fin n → Tile) (v : Tile) :=
  (table fun i => equal (f i) v).bind fun a =>
    let s := univ.filter a
    reg (if h : s.Nonempty then s.min' h else ⟨0,hn⟩)

theorem lookup_eq {n : ℕ} (hn : 0 < n) (f : Fin n → Tile) (v : Tile) :
    (lookup hn f v).val = Partitions.lookup hn f v := by
  simp only [lookup,Scalar.bind,table,equal_spec,reg,Partitions.lookup]

theorem lookup_cost {n : ℕ} (hn : 0 < n) (f : Fin n → Tile) (v : Tile) :
    (lookup hn f v).ops = n*3 := by
  simp [lookup,Scalar.bind,table,equal,reg,smul_eq_mul]

variable {J : Type} [Fintype J] [Nonempty J] {P : Problem J} {b : State J} {n : ℕ}
  (m : Store P b n)

def edge (j : J) (e : Fin P.ne) : ℝ :=
  let f := (m.tree j P.N).val
  f.edge (min e.val f.n)

omit [Nonempty J] in
theorem edge_ok (j : J) (e : Fin P.ne) : edge m j e ∈ Set.Icc (0:ℝ) 1 :=
  (m.tree j P.N).val.bounded (min_le_right _ _)

def coarse (j : J) (i : Fin P.nc) := (m.tree j P.K).val.tile i.val

def tiles := table fun j => table fun e : Fin P.ne =>
  let c := (m.tree j P.K).val
  (first c (edge m j e) (edge_ok m j e)).bind fun i => reg (c.tile i)

def tags := table fun j => table fun e : Fin P.ne =>
  lookup P.nc_pos (coarse m j) ((tiles m).val j e)

def representatives := table fun j => table fun k : Fin P.nc =>
  lookup P.ne_pos ((tiles m).val j) (coarse m j k)

theorem tile_eq [DecidableEq J] (j : J) (e : Fin P.ne) :
    (tiles m).val j e = m.plan.r.grid.C j e := by
  simp only [tiles,table,Scalar.bind,reg,first_eq]
  rfl

theorem tags_eq [DecidableEq J] (j : J) (e : Fin P.ne) :
    (tags m).val j e = m.plan.r.frame.labels.tag j e := by
  simp only [tags,table,lookup_eq,tile_eq]
  rfl

theorem representatives_eq [DecidableEq J] (j : J) (i : Fin P.nc) :
    (representatives m).val j i = m.plan.r.frame.labels.rep j i := by
  simp only [representatives,table,lookup_eq]
  rw [show (tiles m).val j = m.plan.r.grid.C j from funext (tile_eq m j)]
  rfl

theorem label_cost :
    (tiles m).ops + (tags m).ops + (representatives m).ops ≤ 9*P.axes^2 := by
  have h : (tiles m).ops ≤ Fintype.card J * (P.ne * (P.nc*3)) := by
    apply table_ops
    intro j
    conv => rhs; lhs; rw [← Fintype.card_fin P.ne]
    apply table_ops
    intro e
    simp only [Scalar.bind,first_cost,reg,add_zero]
    exact Nat.mul_le_mul_right 3 (m.tree_lengths j).1
  have hc : P.nc ≤ P.axes := by unfold Problem.axes;omega
  have d := P.extents.2.2.2.1
  have e := Nat.mul_le_mul d hc
  simp only [tags,representatives,table,lookup_cost,sum_const,card_univ,smul_eq_mul,Fintype.card_fin]
  nlinarith

namespace BoxData
open Features
variable {I A E C : Type} [Fintype I] [Fintype A] [Fintype C]
  {Q : Problem I} {a : Atoms I A} {w : I → Law A} {g : Grid Q a w E}

def scale (x : Tile) (v p : ℝ) :=
  let gap := (((reg v).sub (reg x.c)).abs).sub (reg x.h)
  let s := (Initialize.powerR gap ((reg p).sub (reg 1))).div (reg 2)
  (⟨if x.last then 0 else s.val,1+s.ops⟩ : Scalar ℝ)

theorem scale_eq (x : Tile) (v p : ℝ) :
    (scale x v p).val = x.scale v (p-1) ∧ (scale x v p).ops = 7 := ⟨rfl,rfl⟩

def coefficients (L : Labels g C) :=
  table fun i : CoarseKeys I C g.S =>
    let l := i.1
    let j := i.2.1
    let c := i.2.2.1
    let e := L.rep j c
    (scale (g.C j e) (g.m j) Q.p).bind fun v =>
      let b := Limits.threshold v i.2.2.2
      let r := L.restrict l j c
      (⟨(Limits.low r l.2 b,Limits.high r l.2 b),10⟩ : Scalar (ℝ × ℝ))

theorem coefficients_eq (L : Labels g C) :
    (coefficients L).val = fun i => (L.box.lo i,L.box.hi i) := rfl

theorem coefficients_ops (L : Labels g C) :
    (coefficients L).ops = Fintype.card (CoarseKeys I C g.S)*17 := by
  simp only [coefficients,table,Scalar.bind,scale,reg,Scalar.sub,Scalar.div,Scalar.abs,
    Initialize.powerR,sum_const,card_univ,smul_eq_mul]

def tileValues (g : Grid Q a w E) [Fintype E] :=
  table fun j => table fun e =>
    let C := g.C j e
    (scale C (g.m j) Q.p).bind fun x =>
      (((reg (g.v j e)).sub (reg C.c)).div (reg C.h)).bind fun z =>
        (⟨(x,z,decide (0 < x)),1⟩ : Scalar (ℝ × ℝ × Bool))

theorem tileValues_eq [Fintype E] (j : I) (e : E) :
    (tileValues g).val j e = (g.α j e,Frame.normal g j e,decide (0 < g.α j e)) := rfl

theorem tileValues_ops [Fintype E] :
    (tileValues g).ops = Fintype.card I * Fintype.card E * 10 := by
  simp only [tileValues,table,Scalar.bind,scale,reg,Scalar.sub,Scalar.abs,Scalar.div,
    Initialize.powerR,sum_const,card_univ,smul_eq_mul]
  ring

end BoxData

def distinct : List ℝ → Scalar (Finset ℝ)
  | [] => reg ∅
  | x :: l =>
    (distinct l).bind fun s =>
      (⟨if h : x ∈ s then s else s.cons x h,s.card⟩ : Scalar (Finset ℝ))

theorem distinct_eq (l : List ℝ) : (distinct l).val = l.toFinset := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    simp only [distinct,Scalar.bind,ih,List.toFinset_cons]
    split
    · next h => rw [insert_eq_of_mem h]
    · rw [cons_eq_insert]

theorem distinct_cost (l : List ℝ) : (distinct l).ops ≤ l.length^2 := by
  induction l with
  | nil => simp [distinct,reg]
  | cons x l ih =>
    simp only [distinct,Scalar.bind,distinct_eq,List.length_cons]
    have e := List.toFinset_card_le l
    nlinarith

def boundaries {I : Type} [Fintype I] (B : ℝ) (g : I → Tile) :=
  (table fun i => ((reg (g i).c).sub ((reg B).mul (reg (g i).h)))).bind fun low =>
    (table fun i => ((reg (g i).c).add ((reg B).mul (reg (g i).h)))).bind fun high =>
      reg (univ.toList.map low ++ univ.toList.map high)

theorem boundaries_eq {I : Type} [Fintype I] (B : ℝ) (g : I → Tile) :
    (boundaries B g).val.toFinset = ends B g := by
  ext x
  simp [boundaries,ends,table,Scalar.bind,reg,Scalar.sub,Scalar.add,Scalar.mul]

theorem boundaries_cost {I : Type} [Fintype I] (B : ℝ) (g : I → Tile) :
    (boundaries B g).val.length = 2*Fintype.card I ∧
    (boundaries B g).ops = 4*Fintype.card I := by
  simp [boundaries,table,Scalar.bind,reg,Scalar.add,Scalar.sub,Scalar.mul,two_mul]
  ring

def update {E B : Type} [Fintype E] [Fintype B] (old : Finset ℝ) (v M : ℝ)
    (c : E → Tile) (f : B → Tile) :=
  (boundaries M c).bind fun l => (boundaries M f).bind fun r =>
    distinct (old.toList ++ v :: (l ++ r))

theorem update_eq {E B : Type} [Fintype E] [Fintype B] (old : Finset ℝ) (v M : ℝ)
    (c : E → Tile) (f : B → Tile) : (update old v M c f).val =
      old ∪ (({v} ∪ ends M c) ∪ ends M f) := by
  simp only [update,Scalar.bind,distinct_eq,List.toFinset_append,List.toFinset_cons,
    toList_toFinset,boundaries_eq]
  ext x
  simp only [mem_union,mem_insert,mem_singleton]
  tauto

theorem update_cost {E B : Type} [Fintype E] [Fintype B] (old : Finset ℝ) (v M : ℝ)
    (c : E → Tile) (f : B → Tile) {a : ℕ} (ha : 1 ≤ a) (ho : old.card ≤ a)
    (hc : Fintype.card E ≤ a) (hf : Fintype.card B ≤ a) :
    (update old v M c f).ops ≤ 44*a^2 := by
  have d := distinct_cost (old.toList ++ v :: ((boundaries M c).val ++ (boundaries M f).val))
  simp only [update,Scalar.bind,List.length_append,List.length_cons,length_toList,
    (boundaries_cost M c).1,(boundaries_cost M f).1,(boundaries_cost M c).2,
    (boundaries_cost M f).2] at d ⊢
  have u := Nat.pow_le_pow_left (show old.card+(2*Fintype.card E+2*Fintype.card B+1) ≤
    6*a by omega) 2
  have h : a ≤ a^2 := by nlinarith
  nlinarith

def keys (s : Finset ℝ) :=
  let valid := s.toList.filter fun x => decide (0 ≤ x ∧ x ≤ 1)
  (⟨valid,s.card*2⟩ : Scalar (List ℝ)).bind fun l => distinct (0::1::l)

theorem keys_eq (p : Profile) : (keys p.marks).val = p.keys := by
  simp only [keys,Scalar.bind,distinct_eq]
  ext x
  simp [Profile.keys]

theorem keys_ops (s : Finset ℝ) {a : ℕ} (ha : 1 ≤ a) (h : s.card ≤ a) :
    (keys s).ops ≤ 11*a^2 := by
  let f := fun x : ℝ => decide (0 ≤ x ∧ x ≤ 1)
  have e := List.length_filter_le f s.toList
  rw [length_toList] at e
  have u := distinct_cost (0::1::s.toList.filter f)
  rw [List.length_cons,List.length_cons] at u
  have v := Nat.pow_le_pow_left (show (s.toList.filter f).length+1+1 ≤ 3*a by omega) 2
  change s.card*2 + (distinct (0::1::s.toList.filter f)).ops ≤ _
  nlinarith

variable [DecidableEq J] (s : Stage P b) {B : Type} [Fintype B]
    (R : Round s.r.grid (Fin s.K.N) B) (l : Hyp J)

def nextMarks := table fun j => update (m.axis j).marks (s.r.grid.m j)
  s.r.grid.B (s.r.grid.C j) (fun i => (R.boxes l i).fine j)

omit [Nonempty J] [DecidableEq J] in
theorem nextMarks_eq (j : J) :
    (nextMarks m s R l).val j = (m.push s R l j).marks :=
  update_eq _ _ _ _ _

def allKeys := table fun j => keys (m.axis j).marks

omit [DecidableEq J] in
theorem nextMarks_ops (h : n ≤ P.budget) (hb : Fintype.card B ≤ P.outerDim+1) :
    (nextMarks m s R l).ops + (allKeys m).ops ≤ 55*P.axes^3 := by
  have hv (j : J) : (m.axis j).marks.card ≤ P.axes :=
    (m.size j).trans ((Nat.mul_le_mul_right _ h).trans
      ((Nat.le_succ _).trans P.extents.2.2.2.2.2))
  have hc : Fintype.card (Fin s.r.ne) ≤ P.axes := by
    rw [Fintype.card_fin,s.fine]
    exact (Stage.scale P).2.2.1
  have hu : Fintype.card B ≤ P.axes := hb.trans (Stage.scale P).2.2.2.2.2
  have u : (nextMarks m s R l).ops ≤ Fintype.card J*(44*P.axes^2) := by
    apply table_ops
    intro j
    apply update_cost _ _ _ _ _ P.extents.1 (hv j) hc hu
  have v : (allKeys m).ops ≤ Fintype.card J*(11*P.axes^2) :=
    table_ops fun j => keys_ops _ P.extents.1 (hv j)
  refine (Nat.add_le_add u v).trans ?_
  rw [← Nat.mul_add]
  refine (Nat.mul_le_mul_right _ P.extents.2.1).trans_eq ?_
  ring

def scoreTests :=
  table fun i : Hyp J =>
    let z := (reg 2).mul (reg P.ζ)
    (⟨decide (0 < R.π.w i ∧ (R.scores s.r.frame.labels).val i ≤ z.val),z.ops+2⟩ : Scalar Bool)

omit [Nonempty J] in
theorem scoreTests_eq (i : Hyp J) :
    (scoreTests s R).val i = true ↔ 0 < R.π.w i ∧ R.score s.r.frame.labels i ≤ 2*P.ζ := by
  simp only [scoreTests,table,Round.scores_eq,reg,Scalar.mul,decide_eq_true_eq]

theorem local_slot (h : n ≤ P.budget) (hb : Fintype.card B ≤ P.outerDim+1) :
    (tiles m).ops + (tags m).ops + (representatives m).ops +
      (BoxData.coefficients s.r.frame.labels).ops + (BoxData.tileValues s.r.grid).ops +
      (nextMarks m s R l).ops + (allKeys m).ops + (scoreTests s R).ops +
      8*P.axes^5 ≤ 16*P.axes^5 := by
  have h₁ := label_cost m
  have h₂ := nextMarks_ops m s R l h hb
  have h₃ : Fintype.card (Hyp J) ≤ P.axes := by
    rw [Fintype.card_prod,Fintype.card_bool,mul_comm]
    exact P.extents.2.2.1
  have h₄ := (Stage.scale P).2.2.2.2.2
  have h₅ := P.extents.2.2.2.1
  have h₆ : 4 ≤ P.axes := by
    have := Fintype.card_pos (α := J)
    have := P.ne_pos
    unfold Problem.axes
    omega
  have h₇ : P.axes^1 ≤ P.axes^3 := pow_le_pow_right₀ P.extents.1 (by decide)
  have h₈ : P.axes^2 ≤ P.axes^3 := pow_le_pow_right₀ P.extents.1 (by decide)
  have h₉ := Nat.mul_le_mul_right (P.axes^3) (Nat.pow_le_pow_left h₆ 2)
  rw [BoxData.coefficients_ops,BoxData.tileValues_ops,s.coarse_width,Fintype.card_fin,s.fine]
  have ht : (scoreTests s R).ops = Fintype.card (Hyp J)*3 := by
    simp [scoreTests,table,reg,Scalar.mul,smul_eq_mul]
  rw [ht]
  nlinarith

theorem full_post (h : n ≤ P.budget) (hb : Fintype.card B ≤ P.outerDim+1)
    {I : Type} [Fintype I] (μ : Law I) (lab : μ.Support → Hyp J)
    (hi : Fintype.card I ≤ P.Nc) (hs : Fintype.card μ.Support ≤ P.outerDim+1) :
    m.medians.ops + (Scalar.positive μ).ops + (Scalar.condition μ.onSupport lab).ops +
      ((tiles m).ops + (tags m).ops + (representatives m).ops +
      (BoxData.coefficients s.r.frame.labels).ops + (BoxData.tileValues s.r.grid).ops +
      (nextMarks m s R l).ops + (allKeys m).ops + (scoreTests s R).ops +
      8*P.axes^5) ≤ P.postWork :=
  (Nat.add_le_add_left (local_slot m s R l h hb) _).trans (m.post_slot h μ lab hi hs)

theorem pass_cost (h : n ≤ P.budget) (hb : Fintype.card B ≤ P.outerDim+1)
    {I : Type} [Fintype I] (μ : Law I) (lab : μ.Support → Hyp J)
    (hi : Fintype.card I ≤ P.Nc) (hs : Fintype.card μ.Support ≤ P.outerDim+1) :
    m.prepareOps + m.splitOps + (R.scores s.r.frame.labels).ops +
      (m.medians.ops + (Scalar.positive μ).ops + (Scalar.condition μ.onSupport lab).ops +
      ((tiles m).ops + (tags m).ops + (representatives m).ops +
      (BoxData.coefficients s.r.frame.labels).ops + (BoxData.tileValues s.r.grid).ops +
      (nextMarks m s R l).ops + (allKeys m).ops + (scoreTests s R).ops +
      8*P.axes^5)) ≤ P.profileWork := by
  have d := Stage.scale P
  have k := s.coarse_width.le.trans ((le_max_right _ _).trans P.extents.2.2.2.2.1)
  have g : Fintype.card (Fin s.r.ne) ≤ P.axes := by rw [Fintype.card_fin,s.fine];exact d.2.2.1
  have sz : s.r.grid.S ≤ P.axes := d.2.1
  have z := Round.block_bound P.extents.1 k (hb.trans d.2.2.2.2.2) g P.extents.2.1 sz
  have t := Scalar.table_ops fun i => (R.blockScore_ops s.r.frame.labels i).trans z
  have hl : Fintype.card (Hyp J) ≤ P.axes := by
    rw [Fintype.card_prod,Fintype.card_bool,mul_comm]
    exact P.extents.2.2.1
  refine (Nat.add_le_add_left (full_post m s R l h hb μ lab hi hs) _).trans (m.complete_slot h ?_)
  exact t.trans ((Nat.mul_le_mul_right _ hl).trans_eq (by ring))

open Ellipsoid EAH Bang.ScanCost
theorem fine_cost (k : J → ℕ) (hk : ∀ j, k j < s.r.frame.ax.n j) (q : FineGuess J)
    (e : Shape (FineKeys J s.r.grid.S)) (v : FineKeys J s.r.grid.S → ℝ) (x y r : J → ℝ)
    (box : Box (FineKeys J s.r.grid.S)) (ν : ℝ) :
    let d := s.r.frame.cell k hk
    (Scalar.point d s.r.steps q).ops +
      ((Dense.cut e v).ops + (Scalar.evaluate P.γ P.p x y).ops +
      (Scalar.fineRow d.I s.r.grid.v d.fine s.r.grid.S x r).ops +
      (Scalar.screen box ν e.c v).ops + 2) ≤ P.fineWork := by
  have u := s.fine_slot k hk q e v x y r
  have a := P.screen_slot (s.fine_width.le.trans (le_max_left _ _)) box ν e v
  dsimp only at u a ⊢
  omega

theorem coarse_cost [Nonempty (Fin s.r.nc)] (q : ∀ i, s.r.grid.Guess i) (c : J → Fin s.r.ne → ℝ)
    (i : Hyp J) (ξ : s.r.grid.Active → Hyp J → ℝ) (χ : Fin P.spins → s.r.grid.Active → Bool)
    (last : s.r.grid.Active → Bool) (θ : Law (Hyp J))
    (k : J → ℕ) (hk : ∀ j, k j < s.r.frame.ax.n j)
    (μ : Law (Fin s.K.N)) (xs rs : Fin s.K.N → J → ℝ)
    (e : Shape (CoarseKeys J (Fin s.r.nc) s.r.grid.S))
    (v : CoarseKeys J (Fin s.r.nc) s.r.grid.S → ℝ) (ν : ℝ) :
    let z := Scalar.endpoints s.r.grid q
    ((Scalar.screen s.r.frame.labels.box ν e.c v).ops + (Dense.cut e v).ops) +
      (Scalar.certificate (s.r.frame.cell k hk).I s.r.grid.v μ xs rs).ops +
      z.ops + (Scalar.payoffs s.r.grid c z.val).ops +
      (Scalar.slopes s.r.frame.labels.tag c (Frame.normal s.r.grid) i s.r.grid.S).ops +
      ((normalized s.r.grid.T ξ last).ops +
        (positions s.r.grid.v θ (fun a => s.r.grid.read (q a).val)).ops +
        Fintype.card (Hyp J)) +
      (∑ j, ((flags s.r.grid.T ξ (χ j)).ops + 2*P.axes)) ≤ P.coarseWork := by
  have t := s.coarse_slot q c i ξ χ k hk μ xs rs
  have d := P.screen_slot (s.coarse_width.le.trans (le_max_right _ _))
    s.r.frame.labels.box ν e v
  have u := s.crossing_slot ξ last θ q
  have hl : Fintype.card (Hyp J) ≤ P.axes := by
    rw [Fintype.card_prod,Fintype.card_bool,mul_comm]
    exact P.extents.2.2.1
  dsimp only at d t ⊢
  omega

end FixedPoint.Tables

namespace FixedPoint.Arrays.Assembly
open EAH Scalar
variable {I A : Type} [Fintype I] [Fintype A] {P : Box I} {U : EAH.Rows I A}

def thinning (z : Pair P U) :=
  (table fun i => (reg (z.plus i)).sub (reg (z.minus i))).bind fun rhs =>
    (Scalar.sum univ fun a => (reg (z.μ.w a)).mul (reg (U.c a))).bind fun cap =>
      reg (⟨U.g,rhs,U.c,cap⟩ : Simplex.Data A I)

theorem thinning_eq (z : Pair P U) :
    (thinning z).val =
      ⟨U.g,fun i => z.plus i-z.minus i,U.c,z.μ.avg U.c⟩ := rfl

theorem thinning_ops (z : Pair P U) :
    (thinning z).ops = Fintype.card I + Fintype.card A*2 := by
  simp [thinning,table,Scalar.bind,Scalar.sum,reg,Scalar.sub,Scalar.mul,smul_eq_mul]

theorem pair_total (z : Pair P U) :
    (assemble (pairs P U) 0).ops + (thinning z).ops ≤
      Cost.matrix (pairVariables (Fintype.card I) (Fintype.card A))
        (pairConstraints (Fintype.card I) (Fintype.card A)) := by
  have h : ∀ r, (pairs P U r).read.ops ≤ Fintype.card (Columns I A)*2+1 := by
    intro r
    have he : ∀ j, ((pairs P U r).elem j).ops ≤ 2 := by
      intro j
      rcases r with ⟨(_|_),i⟩|a|a|⟨(_|_),i⟩|i|(_|_) <;>
        rcases j with _|_|_|_|_ <;> simp [pairs,parts,indicator,nil,reg,neg,Scalar.sub]
    have ht : (pairs P U r).target.ops ≤ 1 := by
      rcases r with ⟨(_|_),i⟩|a|a|⟨(_|_),i⟩|i|(_|_) <;> simp [pairs,reg,neg,Scalar.sub]
    simpa only [Row.read,Scalar.bind,reg,add_zero] using Nat.add_le_add (table_ops he) ht
  have t := table_ops h
  rw [(pair_size I A).1,(pair_size I A).2] at t
  rw [thinning_ops]
  simp only [assemble,Scalar.bind,reg,table,sum_const_zero,add_zero,Cost.matrix] at t ⊢
  have u : Fintype.card I + Fintype.card A*2 ≤
      2*pairVariables (Fintype.card I) (Fintype.card A) := by unfold pairVariables;omega
  nlinarith

end FixedPoint.Arrays.Assembly
