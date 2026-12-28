import Legacy.Tables

/-! The geometric inputs to a game pass from finite density arrays. -/
noncomputable section
namespace FixedPoint.Front
open Scalar Finset Partition

/-- A finite density array. Neither the cumulative reference law nor a
density function on real inputs is part of this data type. -/
structure Axis where
  n : ℕ
  lo : Fin n → ℝ
  hi : Fin n → ℝ
  weight : Fin n → ℝ

def Axis.area (a : Axis) (x : ℝ) :=
  Scalar.sum univ fun i => (reg (a.weight i)).mul
    ⟨Profile.clamp (a.lo i) (a.hi i) x,2⟩

def Axis.measure (a : Axis) (x : ℝ) :=
  let u : Scalar ℝ := ⟨min x 1,1⟩
  let v : Scalar ℝ := ⟨min x 0,1⟩
  ((u.bind a.area).sub (v.bind a.area)).div ((a.area 1).sub (a.area 0))

variable {J : Type} [Fintype J] {P : Problem J} {b : State J} {n : ℕ}
  (m : Store P b n)

def materialized (j : J) : Axis :=
  let p := m.axis j
  let u := p.orderedKeys.val
  ⟨p.n,fun i => u ⟨i.val,i.isLt.trans p.last⟩,
    fun i => u ⟨i.val+1,lt_of_le_of_lt i.isLt p.last⟩,(m.values j).val⟩

theorem area_eq (j : J) (x : ℝ) :
    (materialized m j).area x = (m.axis j).area x := by
  let p := m.axis j
  have hl (i : Fin p.n) : (materialized m j).lo i = p.edge i.val := by
    simp only [materialized,Profile.ordered_eq,Profile.edge,dif_pos (i.isLt.trans p.last),p]
  have hr (i : Fin p.n) : (materialized m j).hi i = p.edge (i.val+1) := by
    simp only [materialized,Profile.ordered_eq,Profile.edge,
      dif_pos (lt_of_le_of_lt i.isLt p.last : i.val+1 < p.keys.card),p]
  have hw (i : Fin p.n) : (materialized m j).weight i = p.weight i.val := m.values_eq _ i
  unfold Axis.area Profile.area
  change (Scalar.sum (univ : Finset (Fin p.n)) fun i =>
    (reg ((materialized m j).weight i)).mul
      ⟨Profile.clamp ((materialized m j).lo i) ((materialized m j).hi i) x,2⟩) = _
  simp only [hw,hl,hr,Scalar.sum,reg,Scalar.mul]
  rw [Fin.sum_univ_eq_sum_range (fun i => p.weight i * Profile.clamp (p.edge i) (p.edge (i+1)) x)]
  simp [p]

theorem measure_eq (j : J) :
    (materialized m j).measure = (m.axis j).measure := by
  funext x
  simp only [Axis.measure,Profile.measure,show (materialized m j).area = (m.axis j).area
    from funext (area_eq m j)]

def raw (p : Profile) : Axis :=
  ⟨p.n,fun i => p.edge i.val,fun i => p.edge (i.val+1),fun i => p.weight i.val⟩

theorem raw_eq (j : J) : materialized m j = raw (m.axis j) := by
  unfold materialized raw
  dsimp only
  congr 1
  · funext i
    simp only [Profile.ordered_eq,Profile.edge,dif_pos (i.isLt.trans (m.axis j).last)]
  · funext i
    simp only [Profile.ordered_eq,Profile.edge,
      dif_pos (lt_of_le_of_lt i.isLt (m.axis j).last : i.val+1 < (m.axis j).keys.card)]
  · exact funext (m.values_eq j)

def brackets (a : Axis) (read : ℝ → Scalar ℝ) :=
  table fun i => (read (a.lo i)).bind fun v =>
    (read (a.hi i)).bind fun w =>
      (⟨(v,w),2⟩ : Scalar (ℝ × ℝ))

def ready (a : Axis) (read : ℝ → Scalar ℝ) : Prop :=
  let f := (brackets a read).val
  ∃ i, (f i).1 ≤ 1/2 ∧ 1/2 < (f i).2

def interpolate (a : Axis) (read : ℝ → Scalar ℝ) (h : ready a read) : Scalar ℝ :=
  let f := (brackets a read).val
  let i := (Scan.first (fun i => (f i).1 ≤ 1/2 ∧ 1/2 < (f i).2) h).val
  let v := reg (f i).1
  let w := reg (f i).2
  let t := ((reg (1/2)).sub v).div (w.sub v)
  let x := (reg (a.lo i)).add (((reg (a.hi i)).sub (reg (a.lo i))).mul t)
  ⟨x.val,(brackets a read).ops+x.ops⟩

theorem available (j : J) : ready (materialized m j) (materialized m j).measure := by
  rw [measure_eq,raw_eq]
  let p := m.axis j
  have h := m.models j
  obtain ⟨a,c⟩ := Profile.ends_cdf b j
  obtain ⟨i,hi,l,r⟩ := first_crossing (n := p.n)
    (fun i => p.read (p.edge i) ≤ 1/2)
    (by dsimp only;rw [p.first_edge,h.correct,a];norm_num)
    (by dsimp only;rw [p.last_edge,h.correct,c];norm_num)
  exact ⟨⟨i,hi⟩,l,lt_of_not_ge r⟩

theorem interpolate_eq (j : J) :
    interpolate (materialized m j) (materialized m j).measure (available m j) =
      (m.models j).locate := by
  generalize available m j = h
  revert h
  rw [measure_eq,raw_eq]
  intro
  rfl

def medians (u : J → Axis) (h : ∀ j, ready (u j) (u j).measure) :=
  table fun j => interpolate (u j) (u j).measure (h j)

theorem medians_eq : medians (materialized m) (available m) = m.medians := by
  unfold medians Store.medians
  exact congrArg table (funext (interpolate_eq m))

def split (a : Axis) (B K R median : ℝ) (H : ℕ) :=
  Split.root B K R median a.measure H

theorem split_eq (j : J) (R : ℝ) :
    split (materialized m j) P.B P.K R (m.medians.val j) P.H = m.tree j R := by
  rw [split,measure_eq]
  rfl

/-- The finite data read by the two response routines. Fine cell indices
are bounded by the number of leaves on that axis. -/
structure View (J : Type) (ne nc : ℕ) where
  median : J → ℝ
  edge : J → Fin ne → ℝ
  tile : J → Fin ne → Tile
  tag : J → Fin ne → Fin nc
  rep : J → Fin nc → Fin ne
  size : J → ℕ
  fine : ∀ j, Fin (size j) → Tile

def assemble (f c : J → Split.Bare 0 1) (q : J → ℝ) (ne nc : ℕ)
    (he : 0 < ne) (hc : 0 < nc) : View J ne nc :=
  let x := fun j (e : Fin ne) => (f j).edge (min e.val (f j).n)
  let t := fun j (e : Fin ne) =>
    let h : x j e ∈ Set.Icc (0:ℝ) 1 := (f j).bounded (min_le_right _ _)
    (c j).tile (Tables.first (c j) (x j e) h).val
  let a := fun j (i : Fin nc) => (c j).tile i.val
  ⟨q,x,t,fun j e => (Tables.lookup hc (a j) (t j e)).val,
    fun j i => (Tables.lookup he (t j) (a j i)).val,
    fun j => (f j).n,fun j i => (f j).tile i.val⟩

def prepare (u : J → Axis) (q : J → ℝ) (B K N : ℝ) (H ne nc : ℕ)
    (he : 0 < ne) (hc : 0 < nc) : View J ne nc :=
  assemble (fun j => (split (u j) B K N (q j) H).val)
    (fun j => (split (u j) B K K (q j) H).val) q ne nc he hc

variable [Nonempty J] [DecidableEq J]
def visible : View J P.ne P.nc :=
  let f := m.plan.r.frame
  ⟨m.plan.r.grid.m,m.plan.r.grid.v,m.plan.r.grid.C,f.labels.tag,f.labels.rep,
    f.ax.n,fun j i => (m.tree j P.N).val.tile i.val⟩

theorem cell_eq (k : J → ℕ) (hk : ∀ j, k j < m.plan.r.frame.ax.n j) (j : J) :
    (visible m).fine j ⟨k j,hk j⟩ = ((m.plan.r.frame.cell k hk).fine j) := rfl

set_option maxRecDepth 5000 in
theorem visible_eq :
    prepare (materialized m) m.medians.val P.B P.K P.N P.H P.ne P.nc P.ne_pos P.nc_pos =
      visible m := by
  have c : (fun j => split (materialized m j) P.B P.K P.K (m.medians.val j) P.H) =
      fun j => m.tree j P.K := funext fun j => split_eq m j P.K
  have f : (fun j => split (materialized m j) P.B P.K P.N (m.medians.val j) P.H) =
      fun j => m.tree j P.N := funext fun j => split_eq m j P.N
  have cc : (fun j => (split (materialized m j) P.B P.K P.K (m.medians.val j) P.H).val) =
      fun j => (m.tree j P.K).val := funext fun j => congrArg Scalar.val (congrFun c j)
  have ff : (fun j => (split (materialized m j) P.B P.K P.N (m.medians.val j) P.H).val) =
      fun j => (m.tree j P.N).val := funext fun j => congrArg Scalar.val (congrFun f j)
  rw [prepare,cc,ff]
  unfold assemble
  dsimp only
  change View.mk _ _ (Tables.tiles m).val (Tables.tags m).val
    (Tables.representatives m).val _ _ = _
  rw [show (Tables.tiles m).val = m.plan.r.grid.C from funext fun j =>
    funext (Tables.tile_eq m j)]
  rw [show (Tables.tags m).val = m.plan.r.frame.labels.tag from funext fun j =>
    funext (Tables.tags_eq m j)]
  rw [show (Tables.representatives m).val = m.plan.r.frame.labels.rep from funext fun j =>
    funext (Tables.representatives_eq m j)]
  rfl

def run (u : J → Axis) (B K N : ℝ) (H ne nc : ℕ)
    (he : 0 < ne) (hc : 0 < nc) (h : ∀ j, ready (u j) (u j).measure) :=
  prepare u (medians u h).val B K N H ne nc he hc

theorem run_eq :
    run (materialized m) P.B P.K P.N P.H P.ne P.nc P.ne_pos P.nc_pos (available m) =
      visible m := by
  rw [run,medians_eq,visible_eq]

end FixedPoint.Front
