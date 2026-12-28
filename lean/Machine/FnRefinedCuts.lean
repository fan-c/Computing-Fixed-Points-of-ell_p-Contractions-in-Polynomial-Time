import Machine.FnSplice

noncomputable section
namespace FixedPoint.Online.Proof.Rational
open Bits Cells Selection RatGame
variable {S : Type} {p : Env S} {a v u : Point S} {m n i j k w : ℕ}
  {b : Tariff.Size} {D : Band b} {x y r₀ : ℝ}


open Slices
variable {c : Curve m} {names : List String}

open Finset
variable {U V : Profile} {J : Type} [Fintype J] {X : Data J}

theorem keyEdge (U : Profile) (h : i ≤ U.n) : U.edge i ∈ U.keys := by
  rw [Profile.edge,dif_pos (h.trans_lt U.last)]
  exact (U.keys.orderIsoOfFin rfl _).property

theorem keyAt (h : x ∈ U.keys) : ∃ i, i ≤ U.n ∧ U.edge i = x := by
  obtain ⟨i,hi⟩ := U.index h
  exact ⟨i.val,by unfold Profile.n;omega,by rw [Profile.edge,dif_pos i.isLt];exact hi⟩

theorem keyShort [Nonempty J] (g : Measured X U w) (h : x ∈ U.keys) :
    x ∈ Set.Icc (0:ℝ) 1 ∧ Short w x := by
  obtain ⟨i,hi,rfl⟩ := keyAt h
  exact ⟨g.curve.inside hi,g.width _⟩

/-- All knots belong to the next partition, heights still come from the old density. -/
structure Refines (U V : Profile) (c : Curve m) (w : ℕ) : Prop where
  width : Width c w
  every : ∀ i, i ≤ m → c.e i ∈ V.keys
  old : ∀ x ∈ U.keys, c.knot x
  values : ∀ i, i < m → ∀ x, c.e i < x → x < c.e (i+1) → c.u i = U.f x

theorem Refines.bound (g : Refines U V c w) : m ≤ V.n := by
  let f : Fin (m+1) → V.keys := fun i => ⟨c.e i.val,g.every _ (Nat.le_of_lt_succ i.isLt)⟩
  have mono : StrictMono f := by
    intro i j h
    change c.e i.val < c.e j.val
    exact (c.step _ (show i.val < m by change i.val < j.val at h;omega)).trans_le
      (c.ordered h (Nat.le_of_lt_succ j.isLt))
  have h := Fintype.card_le_of_injective f mono.injective
  rw [Fintype.card_fin,Fintype.card_coe] at h
  unfold Profile.n;omega

theorem Refines.add (g : Refines U V c w) (mark : x ∈ V.keys) (small : Short w x)
    (hi : i < m) (l : c.e i < x) (rgt : x < c.e (i+1)) :
    Refines U V (refineAt c i x hi l rgt) w := by
  refine ⟨refine_width g.width small hi l rgt,?_,fun _ h =>
    refine_old hi l rgt (g.old _ h),?_⟩
  · intro k hk
    change newEdge c i x k ∈ V.keys
    unfold newEdge
    split_ifs <;> first | exact mark | apply g.every;omega
  intro k hk y lo top
  obtain ⟨e,_,f⟩ := splitSegment hi l rgt hk
  exact g.values _ (source_lt hi hk) y (e.trans_lt lo) (top.trans_le f)

end FixedPoint.Online.Proof.Rational
