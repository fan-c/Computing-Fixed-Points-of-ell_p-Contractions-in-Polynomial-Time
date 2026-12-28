import RationalEAH.Protocol

noncomputable section
namespace PolyOracle.Provider
open Finset
open Matrix Ellipsoid EAH Approx
variable {n : ℕ}
variable {P : Window n} {rows : List (Row n)}
variable {u : Proxy n} {t : ℕ}
open LP Bits

structure Result (n : ℕ) where
  rows : List (Row n)
  w : Fin rows.length → ℚ

abbrev Respond (n : ℕ) := (Fin n → ℚ) → Row n
def Legal (P : Window n) (f : Respond n) := ∀ q, P.box.inside (gradient q) →
  (f q).pay (gradient q) ≤ 0 ∧ ∀ i, |((f q).g i:ℝ)| ≤ 2

def loop (L : Solver) (P : Window n) (f : Respond n) :
    ℕ → List (Row n) → Proxy n → Option (Result n)
  | 0, _, _ => none
  | d+1, rs, v =>
    let r := f (clip P v)
    match exchange L P rs v r with
    | .ask a => loop L P f d (rs++[r]) a
    | .finish w => some ⟨rs++[r],w⟩

def solve (L : Solver) (P : Window n) (f : Respond n) :=
  loop L P f (fuel P) [] (beginGame P)

def Seen (P : Window n) (f : Respond n) (rows : List (Row n)) :=
  ∀ r ∈ rows, ∃ rs v, Waiting P rs v ∧ r = f (clip P v)

theorem loop_ok (L : Solver) {f : Respond n} (good : Legal P f) (a : Waiting P rows u)
    (s : Seen P f rows) {d : ℕ} (fuelled : P.N ≤ rows.length+d) :
    ∃ y, loop L P f d rows u = some y ∧ Recovered P y.rows y.w ∧ Seen P f y.rows := by
  induction d generalizing rows u with
  | zero => exact (not_le.mpr a.room fuelled).elim
  | succ d ih =>
    have box := clip_ok (u:=u) a.good
    have old : Seen P f (rows++[f (clip P u)]) := by
      intro r hr
      rcases List.mem_append.mp hr with k|k
      · exact s _ k
      exact ⟨rows,u,a,List.mem_singleton.mp k⟩
    have z := exchange_ok L a (good _ box)
    rw [loop]
    cases k : exchange L P rows u (f (clip P u)) with
    | ask v =>
      rw [k] at z
      exact ih z old (by simp;omega)
    | finish w =>
      rw [k] at z
      exact ⟨_,rfl,z,old⟩

/-- One optimization for each submitted row, followed on the last
row by one test per slot and a final direct solve. -/
def lpCount (n m : ℕ) := m + (m+2*n) + 1

theorem solve_ok (L : Solver) (p : Good P) {f : Respond n} (good : Legal P f)
    {w : ℕ} (h : Short w P.fee) :
    ∃ y, solve L P f = some y ∧ Recovered P y.rows y.w ∧ Seen P f y.rows ∧
      y.rows.length ≤ bound n w ∧ lpCount n y.rows.length ≤ 2*(bound n w+n)+1 := by
  obtain ⟨y,v,t,k⟩ := loop_ok L good (begin_ok p) (by simp [Seen]) (d:=fuel P)
    (by simpa using enough p)
  have b := t.length.trans (capped p (den_short h))
  exact ⟨y,v,t,k,b,by unfold lpCount;omega⟩

theorem last_calls (L : Solver) (a : Minimum (rhs P rows) (coeff rows) univ) :
    (recover L (slots n rows.length) slots_all a).tests + 2 = rows.length+2*n+2 := by
  rw [recover_calls,slots_len]

end PolyOracle.Provider
