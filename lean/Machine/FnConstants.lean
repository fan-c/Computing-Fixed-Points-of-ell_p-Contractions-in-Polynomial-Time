import Machine.FnCounts

noncomputable section
namespace FixedPoint.Online.Proof.Rational
open Bits Cells Selection RatGame
variable {S : Type} {p : Env S} {a v u : Point S} {m n i j k w : ℕ}
  {b : Tariff.Size} {D : Band b} {x y r₀ : ℝ}

open Design
variable {J : Type} [Fintype J] [Nonempty J] {X : Data J} {B : Band (Tariff.Finite.capacity X)}
local instance (s : String) : Decidable (Init.legalName s) := by unfold Init.legalName;infer_instance
local instance (d s : String) : Decidable (Init.other d s) := by unfold Init.other;infer_instance

def keys := layersKeys ++ ["marks","nf","linear","nc"]

theorem Constants.copy (g : Constants p X a) (h : Keeps a v keys)
    (gap : ∀ i, cell v "1/gap" i 0 = cell a "1/gap" i 0) : Constants p X v :=
  ⟨g.toLayers.copy (h.fewer (by decide)) gap,
    (h "marks" (by decide)).trans g.marks,
    (h "nf" (by decide)).trans g.nf,
    (h "linear" (by decide)).trans g.linear,
    (h "nc" (by decide)).trans g.nc⟩

theorem Constants.frame {names : List String} (g : Constants p X a) (f : Same a v names)
    (clean : ∀ s ∈ keys, s ∉ names) (gap : "1/gap" ∉ names) : Constants p X v :=
  g.copy (Keeps.refl.afterSame f clean) (fun _ => f.cell _ gap _ _)

def axisKeys := ["axis","1/m","1/Z","2/edge","2/u"]

theorem initialAxes (dim : num a "d" = n) (room : n ≤ p.K) :
    ∃ v, Runs p startAxes a v ∧ Same a v axisKeys ∧ ∀ i, i < n → Init.Fresh v i := by
  have count : ⌊val a.mem (r "d")⌋₊ = n := by rw [reg,dim,Nat.floor_natCast]
  let R (j : ℕ) (u : Point S) := Same a u axisKeys ∧ ∀ i, i < j → Init.Fresh u i
  apply iterate (p:=p) (R:=R) count room ⟨.refl _,by simp⟩
  rintro i _ u ⟨fr,v⟩
  refine ⟨_,Init.filling u i,?_,?_⟩
  · exact (((((fr.set (s:="axis") (by decide) _).write (s:="1/m") (by decide) _ _ _).write
      (s:="2/edge") (by decide) _ _ _).write (s:="2/edge") (by decide) _ _ _).write
      (s:="2/u") (by decide) _ _ _).write (by decide) _ _ _
  intro j hj
  by_cases h : j = i
  · subst j;constructor <;> simp [Init.fill,afterWrite]
  · have z := v j (by omega)
    constructor <;> simp [Init.fill,afterWrite,afterSet,h,z.total,z.left,z.right,z.height,z.count]

set_option maxHeartbeats 2000000 in
theorem constantsRun (h : Budget p X B) (g : Seed p X a) :
    ∃ v, Runs p Finite.constants a v ∧ Constants p X v ∧
      ∀ i, i < Fintype.card J → Init.Fresh v i := by
  obtain ⟨a₁,s₁,h₁⟩ := parametersRun h g
  obtain ⟨a₂,s₂,h₂⟩ := meshRun h h₁
  obtain ⟨a₃,s₃,h₃⟩ := bandsRun h h₂
  obtain ⟨a₄,s₄,h₄⟩ := resolutionRun h h₃
  obtain ⟨a₅,s₅,h₅⟩ := roundsRun h h₄
  obtain ⟨a₆,s₆,h₆⟩ := gapRun h h₅
  obtain ⟨a₇,s₇,h₇⟩ := countsRun h h₆
  obtain ⟨v,run,fr,axes⟩ := initialAxes h₇.d ((Tariff.Finite.fits X).dim.trans h.fuel)
  have path := (((((s₁.append s₂).append s₃).append s₄).append s₅).append s₆).append s₇
  exact ⟨v,(path.append (.cons run .nil)).blockRun,h₇.frame fr (by decide) (by decide),axes⟩

end FixedPoint.Online.Proof.Rational
