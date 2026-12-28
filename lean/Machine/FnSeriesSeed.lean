import Machine.FnCarry

noncomputable section
namespace FixedPoint.Online.Proof.Rational
open Bits Cells Selection RatGame
variable {S : Type} {p : Env S} {a v u : Point S} {m n i j k w : ℕ}
  {b : Tariff.Size} {D : Band b} {x y r₀ : ℝ}

open Design
variable {J : Type} [Fintype J] [Nonempty J] {X : Data J} {B : Band (Tariff.Finite.capacity X)}
local instance (s : String) : Decidable (Init.legalName s) := by unfold Init.legalName;infer_instance
local instance (d s : String) : Decidable (Init.other d s) := by unfold Init.other;infer_instance

def gridKeys := firstKeys ++ ["B","grid","M"]

omit [Nonempty J] in
theorem Grid.copy (g : Grid p X a) (h : Keeps a v gridKeys) : Grid p X v :=
  ⟨g.toFirst.copy (h.fewer (by decide)),
    (h "B" (by decide)).trans g.precision,
    (congrArg Rat.cast (h "grid" (by decide))).trans g.grid,
    (h "M" (by decide)).trans g.count⟩

def taylorCmd := [powInto "tiny" (1/2) (r "M"),Finite.series (1/2),set "halfSeries" (r "series")]

structure Parameters (p : Env S) (X : Data J) (v : Point S) extends Grid p X v where
  tiny : (num v "tiny":ℝ) = X.t
  halfValue : (num v "halfSeries":ℝ) = half (X.p-1-⌊X.p-1⌋₊) X.Mbits

omit [Nonempty J] in
theorem Parameters.prepared (g : Parameters p X v) :
    Prepared v (X.p-1-⌊X.p-1⌋₊) X.Mbits := ⟨g.count,g.frac,g.halfValue⟩

theorem taylorRun (h : Budget p X B) (g : Grid p X a) :
    ∃ v, Front p taylorCmd a v ∧ Parameters p X v := by
  have fit := Tariff.Finite.fits X
  have tiny {l : ℕ} : Short (B.W l) (1/2:ℝ) := by
    rw [one_div];apply Short.inv;simpa using shortLit (n:=2) (l:=l) B (by decide)
  have halfEq (v : Point S) : (val v.mem (1/2):ℝ) = 1/2 := by
    change ((1/2:ℚ):ℝ) = _;push_cast;rfl
  obtain ⟨u,run,f,z⟩ := intoRun (p:=p) (d:="tiny") (z:=1/2) (e:=r "M") (a:=a)
    (by decide) (halfEq _) g.count (tiny (l:=0))
    ((Nat.le_add_right X.Mbits 7).trans fit.depth) h.fuel (h.cap (by decide))
  have keep : Keeps a u gridKeys := Keeps.refl.afterSame f (by decide)
  have c := g.copy keep
  obtain ⟨v,s,t,pow⟩ := seriesRun (p:=p) c.count c.frac (halfEq u) h.frac tiny fit.depth
    h.fuel (h.cap (by decide))
  have width := store (h.cap (by decide)) (smallHalf h.frac fit.depth)
    (show (num v "series":ℝ) = half (X.p-1-⌊X.p-1⌋₊) X.Mbits from pow)
  exact ⟨v.set "halfSeries" (num v "series"),.cons run (.cons s (.cons (.set rfl width) .nil)),
    g.copy ((keep.afterSame t (by decide)).set (by decide) _),
    (congrArg Rat.cast (t.num "tiny" (by decide))).trans z,pow⟩

theorem parametersRun (h : Budget p X B) (g : Seed p X a) :
    ∃ v, Front p (first++gridCmd++taylorCmd) a v ∧ Parameters p X v := by
  obtain ⟨u,c,f⟩ := firstRun h g
  obtain ⟨v,d,t⟩ := gridRun h f
  obtain ⟨w,e,q⟩ := taylorRun h t
  exact ⟨w,(c.append d).append e,q⟩

end FixedPoint.Online.Proof.Rational
