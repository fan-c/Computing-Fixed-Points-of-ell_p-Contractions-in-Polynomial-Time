import RationalEAH.Resources
import RationalEAH.Count

noncomputable section
namespace PolyOracle.Provider
open Finset
open Matrix Ellipsoid EAH Approx
variable {n : ℕ}
variable {P : Window n} {rows : List (Row n)}
variable {u : Proxy n} {t : ℕ}
open LP Bits

/-- Common size parameter for the *analysis* of entries of the
response. The algorithm uses input denominators directly. -/
def H (n w b : ℕ) := 1024+n+w+b+bound n w

theorem query (a : Waiting P rows u) {w : ℕ} (s : DataSmall P w) :
    P.box.inside (gradient (clip P u)) ∧
    (∀ j, Short (w+n+6) (clip P u j)) ∧ rows.length < P.N ∧ P.N ≤ bound n w :=
  ⟨clip_ok a.good,clip_short a.good s,a.room,capped a.good (den_short s.fee)⟩

/-- Standalone solution with a rational GER. The GER width is needed
only at the actual precision of the queries. -/
theorem rational_game (L : Solver) (p : Good P) {w b : ℕ} (s : DataSmall P w)
    {f : Respond n} (legal : Legal P f)
    (small : ∀ q, P.box.inside (gradient q) → (∀ j, Short (w+n+6) (q j)) → InputRow (f q) b) :
    ∃ y, solve L P f = some y ∧ Seen P f y.rows ∧ Recovered P y.rows y.w ∧
      y.rows.length ≤ bound n w ∧ lpCount n y.rows.length ≤ 2*(bound n w+n)+1 ∧
      (∀ i, Short (H n w b * H n w b^6) (y.w i)) ∧
      ∀ z, Short (2*H n w b+2) (rhs P y.rows z) ∧
        ∀ j, Short (H n w b) (coeff y.rows z j) := by
  obtain ⟨y,e,r,k,l,c⟩ := solve_ok L p legal s.fee
  have a : w ≤ H n w b := by unfold H;omega
  have t : b ≤ H n w b := by unfold H;omega
  have m : ∀ z ∈ y.rows, InputRow z (H n w b) := by
    intro z hz
    obtain ⟨rs,v,hq,rfl⟩ := k z hz
    obtain ⟨box,bits,_⟩ := query hq s
    have t₁ := small _ box bits
    exact ⟨t₁.1.up t,fun j => (t₁.2 j).up t⟩
  have g : DataSmall P (H n w b) :=
    ⟨s.fee.up a,fun i => (s.lo i).up a,fun i => (s.hi i).up a⟩
  exact ⟨y,e,k,r,l,c,r.short (by unfold H;omega) le_rfl (by unfold H;omega)
    (by unfold H;omega) (fun z h => (m z h).2),lp_small g m⟩

end PolyOracle.Provider
