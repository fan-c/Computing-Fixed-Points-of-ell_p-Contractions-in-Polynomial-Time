import Machine.BitTick

noncomputable section
open Finset
namespace FixedPoint.Tariff.Signed.Tape
open One One.Paper Can
open Bits (Band API Code Packed frame Short)
open Bits.Signed (Raw axes mode Stored spanBits pitch bump)
variable {J : Type} [Fintype J] [Nonempty J] {P : Input J} {b : Size} {D : Band b}
  {R S : Ports} {t n : ℕ} {u : Review.Mode} {w : J → Axis} {L : BasicLP}
  {a : J → Raw}

open Bits.Signed (next advance)
variable {Y : Feed P}

def State.mono (v : State b a R) (h : R ⊑ₚ S) : State b a S :=
  ⟨v.trueAxes.mono h,fun j => h (v.total j)⟩

def rebuildAxes (f : Fits b P) (d : Axes b (axes a) R) {t : ℕ} (l : Live P (axes a) t)
    (g : Group (transformed Y (mode a)) (plan P)) (x : ∀ i j, g.x i j ∈ₚ R) :
    Block b R 37 (Axes b (axes (next a g.box))) := by
  have m : Fintype.card g.c.A ≤ b.H := g.small.trans (by have := f.axes;omega)
  have axis (j : J) :
      Block b R 35 (fun S => AxisData b S ((axes (next a g.box)) j) × ∀ x ∈ ((axes (next a g.box)) j).marks, x ∈ₚ S) := by
    have h : ((axes (next a g.box)) j).marks.card+2 ≤ b.H :=
      Nat.add_le_add_right (((axes a j).tally _).trans (by have := l.size j;linarith :
        (axes a j).marks.card+2 ≤ 2*t+2)) _ |>.trans (by have := l.time;have := f.outer;omega)
    have left : Can b R 4 (g.box j).l :=
      (Can.minLaw m g.c.μ _ (fun i => read (x i j)) _ (fun i => read (x i j))).up (by decide)
    have right : Can b R 4 (g.box j).r :=
      Can.minLaw m g.c.μ _ (fun i => (read (x i j)).neg) _ (fun i => read (x i j))
    let I := ↥(axes a j).marks ⊕ Bool
    let raw : I → ℝ := Sum.elim Subtype.val (fun t => if t then (g.box j).l else (g.box j).r)
    have n : Fintype.card I ≤ b.H := by
      simp [I];have := l.time;have := l.size j;have := f.outer;omega
    have data (i : I) : Can b R 4 (raw i) := by
      rcases i with i|(_|_)
      · exact (read (d.marks j _ i.property)).up (by decide)
      · exact right
      · exact left
    have e : ((axes (next a g.box)) j).mesh.marks = univ.image raw := by
      ext x
      simp [axes,Bits.Signed.next,Raw.step,Axis.mesh,Axis.update,mem_image,raw,I,Sum.exists,Bool.exists_bool]
      grind
    have marks (y : ℝ) (hy : y ∈ ((axes (next a g.box)) j).marks) : Can b R 4 y := by
      let i := representative raw y (e ▸ (show y ∈ ((axes (next a g.box)) j).mesh.marks from hy))
      exact i.property ▸ data i.val
    refine ((classifiedImage n raw data _ e).pair (buildAxis _ h marks ?_)).weaken
      (fun _ _ u => u.2)
    intro i
    have inside : ((axes (next a g.box)) j).mesh.edge i ∈ Set.Icc (0:ℝ) 1 := by
      unfold Profile.edge;split
      · exact ((axes (next a g.box)) j).mesh.bounds _
      · exact ⟨zero_le_one,le_rfl⟩
    exact cdf _ (d.axis j) (g.box j) left right
      (Can.ordered ((keyCount ((axes (next a g.box)) j).mesh).trans h) marks i) inside
  exact (Block.all f.dim axis).weaken fun _ _ a => ⟨fun j => (a j).1,fun j => (a j).2⟩


def renew (f : Fits b P) (v : State b a R) (l : Live P (axes a) t)
    (g : Group (transformed Y (mode a)) (plan P)) (x : ∀ i j, g.x i j ∈ₚ R) :
    Block b R 38 (State b (next a g.box)) := by
  have m : Fintype.card g.c.A ≤ b.H := g.small.trans (by have := f.axes;omega)
  have mass (j) : Can b R 30 ((next a g.box j).Z) := by
    have left : Can b R 4 (g.box j).l :=
      (Can.minLaw m g.c.μ _ (fun i => read (x i j)) _ (fun i => read (x i j))).up (by decide)
    have right : Can b R 4 (g.box j).r :=
      Can.minLaw m g.c.μ _ (fun i => (read (x i j)).neg) _ (fun i => read (x i j))
    let I := g.box j
    let d := v.trueAxes.axis j
    have r := d.atPoint right ⟨I.low.trans I.order,I.high⟩
    have z := d.atPoint left ⟨I.low,I.order.trans I.high⟩
    exact ((read (v.total j)).mul (one.add (r.sub z))).up (by decide)
  exact ((rebuildAxes f v.trueAxes l g x).pair
    (Block.all f.dim fun j => (mass j).save)).weaken fun _ _ p => ⟨p.1,p.2⟩

theorem Stock.after (h : Stock P a t) (g : Group (transformed Y (mode a)) (plan P))
    (fail : g.missed) : Stock P (next a g.box) (t+1) := by
  refine ⟨advance a g h.live fail,Bits.Signed.save g h.short h.live.time,?_⟩
  intro j x hx
  let I := g.box j
  change x ∈ insert I.l (insert I.r (a j).p.marks) at hx
  simp only [mem_insert] at hx
  rcases hx with rfl|rfl|hx
  · exact ⟨I.low,I.order.trans I.high⟩
  · exact ⟨I.low.trans I.order,I.high⟩
  · exact h.inside j _ hx

end FixedPoint.Tariff.Signed.Tape
