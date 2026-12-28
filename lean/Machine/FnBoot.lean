import Machine.FnGeometry

noncomputable section
namespace FixedPoint.Online.Proof.Rational
open Bits Cells Selection RatGame
variable {S : Type} {p : Env S} {a v u : Point S} {m n i j k w : ℕ}
  {b : Tariff.Size} {D : Band b} {x y r₀ : ℝ}

open Design
variable {J : Type} [Fintype J] [Nonempty J] {X : Data J} {B : Band (Tariff.Finite.capacity X)}
local instance (s : String) : Decidable (Init.legalName s) := by unfold Init.legalName;infer_instance
local instance (d s : String) : Decidable (Init.other d s) := by unfold Init.other;infer_instance

structure Axis (a : Point S) (j : ℕ) (u : Profile) : Prop where
  count : cell a "1/m" j 0 = u.n
  edge : ∀ i, i ≤ u.n → (cell a "2/edge" j i:ℝ) = u.edge i
  height : ∀ i, i < u.n → (cell a "2/u" j i:ℝ) = u.weight i
  mass : (cell a "1/Z" j 0:ℝ) = u.primitive 1-u.primitive 0

theorem axisStart (f : Init.Fresh a j) : Axis a j Profile.initial := by
  have n : Profile.initial.n = 1 := by
    simp [Profile.n,Profile.keys,Profile.initial]
  have last : Profile.initial.edge 1 = 1 := by rw [← n,Profile.last_edge]
  refine ⟨by rw [f.count,n,Nat.cast_one],?_,?_,?_⟩
  · intro i le
    rw [n] at le
    interval_cases i
    · rw [f.left,Rat.cast_zero,Profile.first_edge]
    · rw [f.right,Rat.cast_one,last]
  · intro i lt
    rw [n] at lt
    rw [show i=0 by omega,f.height,Rat.cast_one];rfl
  · have w : Profile.initial.weight 0 = 1 := rfl
    simp [f.total,Profile.primitive,n,Profile.clamp,w,Profile.first_edge,last]

def axisNames := ["1/m","2/edge","2/u","1/Z"]
theorem Axis.frame {names : List String} {u : Profile} (d : Axis a j u) (f : Same a v names)
    (clean : ∀ s ∈ axisNames, s ∉ names) : Axis v j u :=
  ⟨(f.cell _ (clean _ (by decide)) _ _).trans d.count,fun i h =>
    (congrArg Rat.cast (f.cell _ (clean _ (by decide)) _ _)).trans (d.edge i h),fun i h =>
    (congrArg Rat.cast (f.cell _ (clean _ (by decide)) _ _)).trans (d.height i h),
    (congrArg Rat.cast (f.cell _ (clean _ (by decide)) _ _)).trans d.mass⟩

variable [NeZero p.x.d] {P : Problem (Fin p.x.d)} {level : ℕ}

abbrev boardWidth (p : Env S) [NeZero p.x.d] (P : Problem (Fin p.x.d)) (level : ℕ) :=
  EndFinite.band P (digits p.x) level p.x.snap

structure Axes (p : Env S) [NeZero p.x.d] (P : Problem (Fin p.x.d)) (level n : ℕ)
    (z : Bank (Design.scale (rounded P p.x.snap)) n) (a : Point S) : Prop where
  constants : Constants p (rounded P p.x.snap) a
  table : Geometry.Produced (Design.scale (rounded P p.x.snap)).shape
    ((boardWidth p P level).W 1) a
  data : ∀ j, Axis a j.val (z.axis j)

set_option maxHeartbeats 1600000 in
theorem setup (size : Games.Fits p P level) (hp : (p.x.p:ℝ) = P.p) (he : (p.x.eps:ℝ) = P.ε)
    (b : S) : ∃ u v, Runs p Finite.constants (Proof.seed p b) u ∧
    Runs p Finite.preparePieces u v ∧ val v.mem (r "rounds") = (rounded P p.x.snap).rounds ∧
    Axes p P level _ (Bank.start (Design.scale (rounded P p.x.snap))) v := by
  have budget := budgetFrom size hp he
  obtain ⟨u,run,c,f⟩ := constantsRun budget (initialSeed hp he b)
  have ratio : num u "q" = 1+1/(4*p.x.p) := by
    apply Rat.cast_injective (α:=ℝ)
    rw [c.ratio,Rat.cast_add,Rat.cast_one,Rat.cast_div,Rat.cast_one,Rat.cast_mul,
      Rat.cast_ofNat,hp];rfl
  obtain ⟨v,t,fr,k⟩ := Geometry.prepare size hp u c.bands ratio
  have keep := c.frame fr (by decide) (by decide)
  refine ⟨u,v,run,t,keep.horizon,keep,k,?_⟩
  intro j
  exact (axisStart (f j.val (by rw [Fintype.card_fin];exact j.isLt))).frame fr (by decide)

end FixedPoint.Online.Proof.Rational
