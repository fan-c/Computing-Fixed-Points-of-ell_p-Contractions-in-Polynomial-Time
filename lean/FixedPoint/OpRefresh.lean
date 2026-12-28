import FixedPoint.OpService
import FixedPoint.OpDedup

noncomputable section
open Finset
namespace FixedPoint.Tariff.Signed

open One One.Paper Can
variable {J : Type} [Fintype J] [Nonempty J] {P : Input J} {b : Size} {R S : Ports}

omit [Fintype J] [Nonempty J] in
theorem keyCount (p : Profile) : p.keys.card ≤ p.marks.card+2 := by
  have h := p.size
  unfold Profile.n at h
  omega

def buildAxis (p : Axis) (h : p.marks.card+2 ≤ b.H)
    (u : ∀ x ∈ p.marks, Can b R 4 x)
    (v : ∀ i, Can b R 28 (p.F (p.mesh.edge i))) :
    Block b R 34 (fun S => AxisData b S p × ∀ x ∈ p.marks, x ∈ₚ S) := by
  have w := (keyCount p.mesh).trans h
  have fact := Can.ordered (p:=p.mesh) w u
  have n : Fintype.card (Fin p.mesh.keys.card) ≤ b.H := by simpa using w
  have m : Fintype.card ↥p.marks ≤ b.H := by simp;omega
  have t := (one (b:=b) (R:=R)).save.pair
    ((Block.all m fun i => (u i i.property).save).pair (Block.all n fun i =>
      (fact i.val).save.pair (v i.val).save))
  refine (t.up (l:=34) (by decide)).weaken ?_
  rintro S _ ⟨a,r,k⟩
  refine ⟨⟨p.mesh.last.le.trans w,?_,?_⟩,fun x hx => r ⟨x,hx⟩⟩
  · intro i
    by_cases l : i < p.mesh.keys.card
    · exact (k ⟨i,l⟩).1
    · rwa [Profile.edge,dif_neg l]
  · intro i
    by_cases l : i < p.mesh.keys.card
    · exact (k ⟨i,l⟩).2
    · rwa [Profile.edge,dif_neg l,p.one]

omit [Nonempty J] in
def uniform (h : Fintype.card J ≤ b.H) :
    Block b R 36 (Axes b (fun _ : J => Axis.start)) := by
  have u (x : ℝ) (hx : x ∈ Axis.start.marks) : Can b R 4 x := by simp [Axis.start] at hx
  have m : Axis.start.marks.card+2 ≤ b.H := by simp [Axis.start];have := b.ample;omega
  have n := (keyCount Axis.start.mesh).trans m
  have t := buildAxis Axis.start m u fun i => (Can.ordered n u i).up (by decide)
  exact (Block.all h (fun _ => t)).weaken fun _ _ a => ⟨fun j => (a j).1,fun j => (a j).2⟩

def cdf (p : Axis) (a : AxisData b R p) (I : Interval) (l : Can b R 4 I.l)
    (r : Can b R 4 I.r) {x : ℝ} (u : Can b R 11 x) (h : x ∈ Set.Icc (0:ℝ) 1) :
    Can b R 28 ((p.update I).F x) := by
  have y := a.atPoint u h
  have v := a.atPoint l ⟨I.low,I.order.trans I.high⟩
  have m := (a.atPoint r ⟨I.low.trans I.order,I.high⟩).sub v
  have extra : Can b R 26 (p.extra I x) :=
    (u.le l).test zero ((r.le u).test m (y.sub v))
  exact (y.add extra).div (one.add m)

variable {Y : Feed P} {w : J → Axis}
def rebuild (f : Fits b P) (d : Axes b w R) {t : ℕ} (l : Live P w t)
    (g : Group (transformed Y w) (plan P)) (x : ∀ i j, g.x i j ∈ₚ R) :
    Block b R 37 (Axes b g.nextAxis) := by
  have m : Fintype.card g.c.A ≤ b.H := g.small.trans (by have := f.axes;omega)
  have axis (j : J) :
      Block b R 35 (fun S => AxisData b S (g.nextAxis j) × ∀ x ∈ (g.nextAxis j).marks, x ∈ₚ S) := by
    have h : (g.nextAxis j).marks.card+2 ≤ b.H :=
      Nat.add_le_add_right (((w j).tally _).trans (by have := l.size j;linarith :
        (w j).marks.card+2 ≤ 2*t+2)) _ |>.trans (by have := l.time;have := f.outer;omega)
    have left : Can b R 4 (g.box j).l :=
      (Can.minLaw m g.c.μ _ (fun i => read (x i j)) _ (fun i => read (x i j))).up (by decide)
    have right : Can b R 4 (g.box j).r :=
      Can.minLaw m g.c.μ _ (fun i => (read (x i j)).neg) _ (fun i => read (x i j))
    let I := ↥(w j).marks ⊕ Bool
    let raw : I → ℝ := Sum.elim Subtype.val (fun t => if t then (g.box j).l else (g.box j).r)
    have n : Fintype.card I ≤ b.H := by
      simp [I];have := l.time;have := l.size j;have := f.outer;omega
    have data (i : I) : Can b R 4 (raw i) := by
      rcases i with i|(_|_)
      · exact (read (d.marks j _ i.property)).up (by decide)
      · exact right
      · exact left
    have e : (g.nextAxis j).mesh.marks = univ.image raw := by
      ext x
      simp [Group.nextAxis,Axis.mesh,Axis.update,mem_image,raw,I,Sum.exists,Bool.exists_bool]
      grind
    have marks (y : ℝ) (hy : y ∈ (g.nextAxis j).marks) : Can b R 4 y := by
      let i := representative raw y (e ▸ (show y ∈ (g.nextAxis j).mesh.marks from hy))
      exact i.property ▸ data i.val
    refine ((classifiedImage n raw data _ e).pair (buildAxis _ h marks ?_)).weaken
      (fun _ _ u => u.2)
    intro i
    have inside : (g.nextAxis j).mesh.edge i ∈ Set.Icc (0:ℝ) 1 := by
      unfold Profile.edge;split
      · exact (g.nextAxis j).mesh.bounds _
      · exact ⟨zero_le_one,le_rfl⟩
    exact cdf _ (d.axis j) (g.box j) left right
      (Can.ordered ((keyCount (g.nextAxis j).mesh).trans h) marks i) inside
  exact (Block.all f.dim axis).weaken fun _ _ a => ⟨fun j => (a j).1,fun j => (a j).2⟩

end FixedPoint.Tariff.Signed
