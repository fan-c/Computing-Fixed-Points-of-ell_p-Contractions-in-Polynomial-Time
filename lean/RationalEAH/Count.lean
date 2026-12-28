import RationalEAH.Solve

noncomputable section
namespace PolyOracle.Provider
open Finset
open Matrix Ellipsoid EAH Approx
variable {n : ℕ}
variable {P : Window n} {rows : List (Row n)}
variable {u : Proxy n} {t : ℕ}
open LP Bits

/-- Instrument the same LP branches, counting value calls as solves.
A certificate is normalized only on the negative branch. -/
def charged (L : Solver) (P : Window n) (rows : List (Row n)) (u : Proxy n) (r : Row n) :
    Answer (rows++[r]) × ℕ :=
  let rs := rows++[r]
  let again : Answer rs × ℕ := (.ask (seek P (fuel P) (next P u r.g)).1,1)
  match L (Indices n rs.length) (Fin n) (rhs P rs) (coeff rs) univ with
  | .empty _ _ => again
  | .opt a =>
    if h : a.value < 0 then
      let y := recover L (slots n rs.length) slots_all a
      let cert : Dual P rs := ⟨y.w,y.law,y.read,y.zero,y.basic,
        y.priceEq.trans_lt (by exact_mod_cast h)⟩
      (.finish (fraction cert),y.tests+2)
    else again

def debit {rs : List (Row n)} : Answer rs → ℕ
  | .ask _ => 1
  | .finish _ => rs.length+2*n+2

theorem charged_ok (L : Solver) (r : Row n) :
    charged L P rows u r =
      (exchange L P rows u r,debit (exchange L P rows u r)) := by
  simp only [charged,exchange,alternative]
  cases L (Indices n (rows++[r]).length) (Fin n) (rhs P (rows++[r]))
      (coeff (rows++[r])) univ with
  | empty => rfl
  | opt a =>
    by_cases h : a.value < 0
    · simp only [dif_pos h,debit,last_calls]
    simp only [dif_neg h,debit]

def meter (L : Solver) (P : Window n) (f : Respond n) :
    ℕ → List (Row n) → Proxy n → Option (Result n × ℕ × ℕ)
  | 0, _, _ => none
  | d+1, rs, v =>
    let r := f (clip P v)
    let e := charged L P rs v r
    match e.1 with
    | .ask a => (meter L P f d (rs++[r]) a).map fun z => (z.1,z.2.1+1,z.2.2+e.2)
    | .finish w => some (⟨rs++[r],w⟩,1,e.2)

theorem meter_ok (L : Solver) (f : Respond n) {d : ℕ} {y : Result n}
    (h : loop L P f d rows u = some y) :
    ∃ g l, meter L P f d rows u = some (y,g,l) ∧
      rows.length+g = y.rows.length ∧ rows.length+l = lpCount n y.rows.length := by
  induction d generalizing rows u with
  | zero => contradiction
  | succ d ih =>
    rw [loop] at h
    rw [meter]
    simp only [charged_ok]
    cases e : exchange L P rows u (f (clip P u)) with
    | ask a =>
      rw [e] at h
      obtain ⟨g,l,b,x,z⟩ := ih h
      refine ⟨g+1,l+1,?_,?_,?_⟩
      · simp [b,debit]
      · simp at x;omega
      simp at z;omega
    | finish w =>
      rw [e] at h
      cases h
      refine ⟨1,_,rfl,?_,?_⟩
      · simp
      simp [debit,lpCount];omega

theorem counted (L : Solver) (p : Good P) {f : Respond n} (good : Legal P f)
    {w : ℕ} (h : Short w P.fee) :
    ∃ y g l, solve L P f = some y ∧
      meter L P f (fuel P) [] (beginGame P) = some (y,g,l) ∧
      Recovered P y.rows y.w ∧ Seen P f y.rows ∧
      g = y.rows.length ∧ l = lpCount n g ∧
      g ≤ bound n w ∧ l ≤ 2*(bound n w+n)+1 := by
  obtain ⟨y,e,r,s,m,v⟩ := solve_ok L p good h
  obtain ⟨g,l,a,b,c⟩ := meter_ok L f e
  simp only [List.length_nil,Nat.zero_add] at b c
  subst g l
  exact ⟨y,_,_,e,a,r,s,rfl,rfl,m,v⟩

end PolyOracle.Provider
