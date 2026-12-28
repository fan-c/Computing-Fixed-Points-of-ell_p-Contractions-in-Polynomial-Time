import Machine.FnOuterData

noncomputable section
namespace FixedPoint.Online.Proof.Rational
open Bits Cells Selection RatGame
variable {S : Type} {p : Env S} {a v u : Point S} {m n i j k w : ℕ}
  {b : Tariff.Size} {D : Band b} {x y r₀ : ℝ}

open Finset
variable {I : Type} [Fintype I] {f : I → ℝ} {l : ℕ}

def partialSum (ord : I → ℕ) (f : I → ℝ) (i : ℕ) :=
  ∑ k ∈ univ.filter (fun t => ord t < i), f k

theorem partialFirst (ord : I → ℕ) (f : I → ℝ) : partialSum ord f 0 = 0 := by
  simp [partialSum]

theorem partialLast {ord : I → ℕ} {i : ℕ} (lt : ∀ t, ord t < i) (f : I → ℝ) :
    partialSum ord f i = ∑ t, f t := by
  rw [partialSum,filter_true_of_mem (fun t _ => lt t)]

theorem partialNext {ord : I → ℕ} (one : Function.Injective ord) (f : I → ℝ) (k : I) :
    partialSum ord f (ord k+1) = partialSum ord f (ord k)+f k := by
  classical
  have add : univ.filter (fun t => ord t < ord k + 1) =
      insert k (univ.filter (fun t => ord t < ord k)) := by
    ext i
    have eq : i=k ↔ ord i=ord k := one.eq_iff.symm
    simp [eq];omega
  rw [partialSum,add,sum_insert (by simp),add_comm];rfl

theorem partialSize (D : Band b) (count : Fintype.card I ≤ b.H)
    (terms : ∀ i, Short (64*D.W l) (f i)) (ord : I → ℕ) (k : ℕ) :
    Short (D.W (l+1)) (partialSum ord f k) := by
  simpa [partialSum] using seriesSize D count (Bits.zero.up (Nat.zero_le _)) terms
    (univ.filter (fun t => ord t < k))

def order2 {m n : ℕ} (i : Fin m × Fin n) := flat i.1 i.2
theorem unique2 {m n : ℕ} : Function.Injective (order2 (m:=m) (n:=n)) :=
  fun _ _ h => Prod.ext (flatUnique h).1 (flatUnique h).2

theorem few {m n : ℕ} (h : m * n ≤ b.H) : Fintype.card (Fin m × Fin n) ≤ b.H := by
  simpa only [Fintype.card_prod,Fintype.card_fin] using h

theorem setReal {s : String} {e : E} (width : Short n x) (room : n ≤ p.W)
    (y : (val a.mem e:ℝ) = x) : Runs p (set s e) a (a.set s (val a.mem e)) := by
  apply Runs.set rfl;apply fits _ room;rw [y];exact width

end FixedPoint.Online.Proof.Rational
