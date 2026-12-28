import Machine.FnRefinedCuts

noncomputable section
namespace FixedPoint.Online.Proof.Rational
open Bits Cells Selection RatGame
variable {S : Type} {p : Env S} {a v u : Point S} {m n i j k w : ℕ}
  {b : Tariff.Size} {D : Band b} {x y r₀ : ℝ}


open Slices
variable {c : Curve m} {names : List String}

open Finset
variable {U V : Profile} {J : Type} [Fintype J] {X : Data J}

theorem insertMark {axis value : E} (g : Slices.Reads a j c) (valid : Refines U V c w)
    (fuel : m ≤ p.K) (width : m+1 ≤ p.W) (room : w ≤ p.W)
    (axisEq : val a.mem axis = j) (roomJ : j ≤ p.W)
    (cut : (val (a.set "ja" j).mem value:ℝ) = x) (hx : x ∈ Set.Icc (0:ℝ) 1)
    (mark : x ∈ V.keys) (small : Short w x) :
    ∃ y n, ∃ d : Curve n, Runs p (insertKnot axis value) a y ∧ Wall a y j insertKeys ∧
      Slices.Reads y j d ∧ n ≤ m+1 ∧ Refines U V d w ∧ d.knot x ∧ ∀ z, c.knot z → d.knot z := by
  obtain ⟨k,v,seek,f,hk,e,before⟩ := seekKnot g fuel (Nat.le_of_succ_le width) axisEq roomJ
    cut hx (small.up room)
  have data := g.frame f.frame (by decide)
  have same : Wall a v j insertKeys :=
    (Wall.fromSame f.frame (by decide)).more (by decide)
  have test : val v.mem testCut = 1 ↔ x < c.e k := by
    change (if num v "cut" < cell v "2/edge" ⌊num v "ja"⌋₊ ⌊num v "pos"⌋₊
      then (1:ℚ) else 0) = 1 ↔ _
    rw [f.axis,f.pos,Nat.floor_natCast,Nat.floor_natCast,← data.edge _ hk,← f.cut,Rat.cast_lt]
    simp
  rcases e.eq_or_lt with eq|lt
  · have skip : Runs p (onlyIf testCut splitCode) v v :=
      Walk.ifNo (test.not.mpr (by rw [eq];exact lt_irrefl _))
    exact ⟨v,m,c,(seek.append (.cons skip .nil)).blockRun,same,data,Nat.le_succ _,valid,
      ⟨k,hk,eq.symm⟩,fun _ z => z⟩
  cases k with
  | zero =>
    rw [c.first] at lt
    exact (hx.1.not_gt lt).elim
  | succ i =>
    have l := before _ (Nat.lt_succ_self i)
    obtain ⟨y,run,fr,d⟩ := splice data f.axis f.pos f.cut small hk l lt valid.width room width fuel
    have step : Runs p (onlyIf testCut splitCode) v y := Walk.ifYes (test.mpr lt) run
    refine ⟨y,_,_,(seek.append (.cons step .nil)).blockRun,same.trans fr,d,le_rfl,
      valid.add mark small hk l lt,refine_new hk l lt,fun _ => refine_old hk l lt⟩

end FixedPoint.Online.Proof.Rational
