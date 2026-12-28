import FixedPoint.Resident

/-! Reference states are proof witnesses. The only subdivision inputs used
by the forward games are the median and the two generated chains. -/
noncomputable section
open Finset
namespace FixedPoint
open Partition EAH

variable {J : Type} [Fintype J] [Nonempty J] {P : Problem J} {b t : State J}

structure Reference (b : State J) (xs : List ℝ) where
  t : State J
  history : Cuts b xs.length t
  sub : Subdivision b t
  aligned : ∀ j x, x ∈ xs → t.separates j x

def reference (b : State J) : (xs : List ℝ) → Reference b xs
  | [] => ⟨b,.start,⟨fun _ i => i,fun _ _ => le_rfl,fun _ _ => le_rfl,fun _ _ => rfl⟩,by simp⟩
  | x :: xs => by
    let s := reference b xs
    let f := fun _ : J => x
    refine ⟨s.t.splitAt f,.step s.history f,s.sub.trans (s.t.subdivide f),?_⟩
    intro j y hy
    rcases List.mem_cons.mp hy with rfl|h
    · exact s.t.split_separates _ _
    · exact State.preserved (s.t.subdivide f) (s.aligned j y h)

namespace Partitions
variable (s : Partitions P t)

def copyTo [DecidableEq J] {n : ℕ} (h : Cuts b n t)
    (all : ∀ j x, x ∈ windows P.B P.H 0 1 → t.separates j x)
    (hm : ∀ j, b.cdf j (s.m j) = 1/2) :
    {d : Layout P b // d.nc = P.nc ∧ d.ne = P.ne ∧ d.prepare.exactWindows} := by
  let ks := univ.biUnion s.breaks
  let plan := reference b ks.toList
  let u := plan.t
  let r := ks.toList.length
  have hr : r ≤ ks.card := by simp [r]
  have h' : Cuts b r u := plan.history
  have sep (j : J) x (hx : x ∈ ks) : u.separates j x :=
    plan.aligned j x (by simpa using hx)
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
  refine ⟨v.layout plan.sub,rfl,rfl,rfl,⟨r,hr.trans s.number,h'⟩,
    fun j => ⟨hm j,hm' j⟩,?_,?_⟩
  · intro j e
    have he : u.align j P.B (v.tile j e) := hc j _ (v.chosen j e).1
    exact ⟨he,(h'.window hb he).ge.trans (v.valid j e).2.2.1⟩
  · intro k hk j
    have he : u.align j P.B ((v.fine j).tile (k j)) := hf j _ (hk j)
    exact ⟨he,(h'.window hb he).ge.trans ((v.fine j).good _ (hk j)).2.2.1⟩

end Partitions

def EAH.dimensions (I : Type) [Fintype I] [Nonempty I] {ζ : ℝ}
    (hζ : 0 < ζ) (hz : ζ ≤ 1) :
    {K : Kit I ζ // K.N = calls (Fintype.card I) ζ} := by
  classical
  have hd : 1 ≤ (Fintype.card I:ℝ) := by exact_mod_cast Fintype.card_pos
  have hd' : 0 < (Fintype.card I:ℝ) := by linarith
  refine ⟨⟨Ellipsoid.Shape I,tolerance (Fintype.card I) ζ,radius (Fintype.card I),?_,?_,
    (radius_exact _).symm.le,?_,(gap_exact Fintype.card_pos ζ).le,
    Ellipsoid.central (by unfold tolerance;positivity) (by unfold radius;positivity),
    fun P h b => exact_lp I P h b _ (Nat.zero_lt_succ _)⟩,rfl⟩
  · unfold tolerance;positivity
  · rw [tolerance,div_le_iff₀ (by positivity)];linarith
  · unfold radius;positivity

variable [DecidableEq J]
def Store.plan {n : ℕ} (a : Store P b n) : Stage P b := by
  let m := fun j => (a.models j).median.val
  have hm (j : J) : b.cdf j (m j) = 1/2 := (a.models j).median.property.2
  let xs := windows P.B P.H 0 1 ∪ univ.image m
  let g := reference b xs.toList
  have ha (j : J) : g.t.separates j (m j) :=
    g.aligned j _ (Finset.mem_toList.mpr (mem_union_right _ (mem_image_of_mem _ (mem_univ _))))
  have hw (j : J) x (hx : x ∈ windows P.B P.H 0 1) : g.t.separates j x :=
    g.aligned j x (Finset.mem_toList.mpr (mem_union_left _ hx))
  let p := a.make g.history hw m (fun j => g.history.median j (m j) (hm j) (ha j))
  let v := p.val.copyTo g.history hw (by rw [p.property];exact hm)
  let r := v.val.prepare
  have c : r.nc = P.nc := v.property.1
  letI : Nonempty (Fin r.nc) := ⟨⟨0,c.symm ▸ P.nc_pos⟩⟩
  let f := EAH.dimensions (FineKeys J r.grid.S) P.zeta_pos P.zeta_lt_one.le
  let z := EAH.dimensions (CoarseKeys J (Fin r.nc) r.grid.S) P.zeta_pos P.zeta_lt_one.le
  refine ⟨r,c,v.property.2.1,v.property.2.2,f.val,z.val,f.property.trans ?_,z.property.trans ?_⟩
  · rw [fine_dimension];rfl
  · rw [coarse_dimension,Fintype.card_fin,c];rfl

def finiteRun (O : Oracle) (P : Problem J) : Driver.Output P P.start :=
  Resident.solve O P (fun a => a.plan)

theorem finite_correct (O : Oracle) (P : Problem J) :
    let r := finiteRun O P
    r.rounds ≤ P.budget ∧ InCube r.x ∧ dp P.p (P.F₀ r.x) r.x ≤ P.ε ∧
    ((r.rounds*P.Nc*P.Nf:ℕ):ℝ) ≤ P.bound 740 :=
  Resident.sound O P (fun a => a.plan)

end FixedPoint
