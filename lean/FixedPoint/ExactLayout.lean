import FixedPoint.Breakpoints

/-! A common refinement proves existence. Only the median and the boundaries
of the two selected partitions need to be retained in the next state. -/
noncomputable section
open Finset
namespace FixedPoint
open Partition
variable {J : Type} [Fintype J] [Nonempty J] {P : Problem J} {b t u : State J}

def Problem.breaks (P : Problem J) :=
  Fintype.card J*(1 + (P.nc+P.nc) + (P.ne+P.ne))

def Prepared.exactWindows (r : Prepared P b) :=
  r.a = r.t.center ∧ (∃ n ≤ P.breaks, Cuts b n r.t) ∧
  (∀ j, b.cdf j (r.grid.m j) = 1/2 ∧ r.t.separates j (r.grid.m j)) ∧
  (∀ j e, r.t.align j r.grid.B (r.grid.C j e) ∧
    b.integral j r.grid.B (r.grid.C j e) ≤ 1/r.grid.K) ∧
  ∀ k hk j, r.t.align j r.grid.B ((r.frame.cell k hk).fine j) ∧
    b.integral j r.grid.B ((r.frame.cell k hk).fine j) ≤ 1/P.N

omit [Fintype J] [Nonempty J] in
theorem common (b : State J) (s : Finset ℝ) :
    ∃ t n, n ≤ s.card ∧ Cuts b n t ∧ ∀ j x, x ∈ s → t.separates j x := by
  classical
  obtain ⟨t,h,h'⟩ := Cuts.all b (s.image (fun x (_ : J) => x))
  exact ⟨t,_,card_image_le,h,fun j x hx => h' _ (mem_image_of_mem _ hx) j⟩

namespace Partitions
variable (s : Partitions P t)

def breaks (j : J) : Finset ℝ :=
  ({s.m j} ∪ (s.coarse j).borders P.B) ∪ (s.fine j).borders P.B

theorem number : (univ.biUnion s.breaks).card ≤ P.breaks := by
  have h (j : J) : (s.breaks j).card ≤ 1 + (P.nc+P.nc) + (P.ne+P.ne) := by
    unfold breaks
    refine (card_union_le _ _).trans (Nat.add_le_add ?_ ?_)
    · refine (card_union_le _ _).trans (Nat.add_le_add (card_singleton _).le ?_)
      exact ((s.coarse j).number _).trans (Nat.add_le_add (s.short j) (s.short j))
    · exact ((s.fine j).number _).trans (Nat.add_le_add (s.fit j).le (s.fit j).le)
  refine card_biUnion_le.trans ((sum_le_sum (fun j _ => h j)).trans ?_)
  simp [Problem.breaks]

omit [Fintype J] [Nonempty J] in
theorem recheck {n m : ℕ} (h : Cuts b n t) (h' : Cuts b m u) {j : J} {B : ℝ} (hb : 0 ≤ B)
    {C : Tile} (ha : t.align j B C) (hb' : u.align j B C) :
    (u.w j).avg (fun i => flag (C.W B (u.center.u j i))) =
    (t.w j).avg (fun i => flag (C.W B (t.center.u j i))) :=
  (h'.window hb hb').trans (h.window hb ha).symm

theorem change_law {n r : ℕ} (h : Cuts b n t) (h' : Cuts b r u)
    (all : ∀ j x, x ∈ windows P.B P.H 0 1 → t.separates j x)
    (j : J) (R : ℝ) (hR : P.K ≤ R) {C : Tile}
    (valid : (P.rule t s.m j R hR).valid C) (ok : u.align j P.B C) :
    (P.rule u s.m j R hR).valid C := by
  have ht : t.align j P.B C :=
    fun e => ⟨all j _ (valid.2.2.2 e).1,all j _ (valid.2.2.2 e).2⟩
  exact ⟨valid.1,valid.2.1,(recheck h h' (by linarith [P.B_four]) ht ok).le.trans
    valid.2.2.1,valid.2.2.2⟩

theorem transfer [DecidableEq J] {n : ℕ} (h : Cuts b n t)
    (all : ∀ j x, x ∈ windows P.B P.H 0 1 → t.separates j x)
    (hm : ∀ j, b.cdf j (s.m j) = 1/2) :
    ∃ d : Layout P b, d.nc = P.nc ∧ d.ne = P.ne ∧ d.prepare.exactWindows := by
  obtain ⟨u,r,hr,h',sep⟩ := common b (univ.biUnion s.breaks)
  have ha (j : J) (x : ℝ) (hx : x ∈ s.breaks j) : u.separates j x :=
    sep j _ (mem_biUnion.mpr ⟨j,mem_univ _,hx⟩)
  have hm' (j : J) : u.separates j (s.m j) :=
    ha j _ (mem_union_left _ (mem_union_left _ (mem_singleton_self _)))
  have hc (j : J) := (s.coarse j).aligned (t := u) (j := j) (B := P.B)
    (fun x hx => ha j x (mem_union_left _ (mem_union_right _ hx)))
  have hf (j : J) := (s.fine j).aligned (t := u) (j := j) (B := P.B)
    (fun x hx => ha j x (mem_union_right _ hx))
  let v : Partitions P u := {
    m := s.m
    balanced := fun j => h'.median j _ (hm j) (hm' j)
    coarse := fun j => (s.coarse j).retest _ (fun i hi =>
      s.change_law h h' all j _ le_rfl ((s.coarse j).good i hi) (hc j i hi))
    fine := fun j => (s.fine j).retest _ (fun i hi =>
      s.change_law h h' all j _ P.N_ge ((s.fine j).good i hi) (hf j i hi))
    short := s.short
    fit := s.fit
  }
  have hb : 0 ≤ P.B := by linarith [P.B_four]
  refine ⟨v.layout h'.sub.some,rfl,rfl,rfl,⟨r,hr.trans s.number,h'⟩,
    fun j => ⟨hm j,hm' j⟩,?_,?_⟩
  · intro j e
    have he : u.align j P.B (v.tile j e) := hc j _ (v.chosen j e).1
    exact ⟨he,(h'.window hb he).ge.trans (v.valid j e).2.2.1⟩
  · intro k hk j
    have he : u.align j P.B ((v.fine j).tile (k j)) := hf j _ (hk j)
    exact ⟨he,(h'.window hb he).ge.trans ((v.fine j).good _ (hk j)).2.2.1⟩

end Partitions

theorem exact_layout [DecidableEq J] (P : Problem J) (b : State J) :
    ∃ d : Layout P b, d.nc = P.nc ∧ d.ne = P.ne ∧ d.prepare.exactWindows := by
  choose m _ hm using b.median_exists
  obtain ⟨t,n,_,h,sep⟩ := common b (windows P.B P.H 0 1 ∪ univ.image m)
  have ha (j : J) : t.separates j (m j) :=
    sep j _ (mem_union_right _ (mem_image_of_mem _ (mem_univ _)))
  obtain ⟨s,hs⟩ := Partitions.make P t m (fun j => h.median j (m j) (hm j) (ha j))
  exact s.transfer h (fun j x hx => sep j x (mem_union_left _ hx)) (by rw [hs];exact hm)

theorem layout_exists [DecidableEq J] (P : Problem J) (b : State J) :
    ∃ d : Layout P b, d.nc = P.nc ∧ d.ne = P.ne := by
  obtain ⟨d,c,e,_⟩ := exact_layout P b
  exact ⟨d,c,e⟩

end FixedPoint
