import Machine.FnPartitionDone

noncomputable section
namespace FixedPoint.Online.Proof.Rational
open Bits Cells Selection RatGame
variable {S : Type} {p : Env S} {a v u : Point S} {m n i j k w : ℕ}
  {b : Tariff.Size} {D : Band b} {x y r₀ : ℝ}

open Finset
variable {I : Type} [Fintype I] {f : I → ℝ} {l : ℕ}

theorem seriesSize (D : Band b) (count : Fintype.card I ≤ b.H)
    (initial : Short (D.W l) x) (terms : ∀ i, Short (64*D.W l) (f i)) (s : Finset I) :
    Short (D.W (l+1)) (x + ∑ j ∈ s, f j) := by
  have r := (card_le_univ s).trans count
  have a := Nat.mul_le_mul r (by omega : 64*D.W l+1 ≤ 64*D.W l+64)
  exact (initial.add (Short.sum s f (fun i _ => terms i))).up (le_trans (by omega) (enlarge D l))

theorem seriesZero (D : Band b) (count : Fintype.card I ≤ b.H)
    (terms : ∀ i, Short (64*D.W l) (f i)) : Short (D.W (l+1)) (∑ j, f j) := by
  simpa using seriesSize D count (Bits.zero.up (Nat.zero_le _)) terms univ

theorem sameSet {names : List String} {s : String} {e : E}
    (h : Same a v names) (ok : s ∈ names)
    (width : Short n x) (room : n ≤ p.W) (y : (val v.mem e:ℝ) = x) :
    ∃ u, Runs p (set s e) v u ∧ Same a u names ∧ (num u s:ℝ) = x := by
  have z : bitsOK p.W (val v.mem e) := by apply fits _ room;rw [y];exact width
  refine ⟨_,.set rfl z,h.set ok _,?_⟩
  rw [Init.read_set,if_pos rfl,y]

theorem series (D : Band b) {f : I → ℝ} (idx : I ≃ Fin n) {s t : String} {len e : E}
    (diff : s ≠ t) (cnt : ⌊val a.mem len⌋₊ = n) (fuel : n ≤ p.K) (small : n ≤ b.H)
    (room : D.W (l+1) ≤ p.W) (initial : (num a t:ℝ) = x) (wide : Short (D.W l) x)
    (widths : ∀ i, Short (64*D.W l) (f i))
    (read : ∀ (i : I) (u : Point S), Same a u [s,t] → num u s = (idx i).val →
      (val u.mem e:ℝ) = f i) :
    ∃ v, Runs p (times s len (inc t e)) a v ∧ Same a v [s,t] ∧
      (num v t:ℝ) = x+∑ i, f i := by
  classical
  have size : Fintype.card I ≤ b.H := by rw [Fintype.card_congr idx,Fintype.card_fin];exact small
  let cut (j : ℕ) := univ.filter (fun i => (idx i).val < j)
  let R (j : ℕ) (v : Point S) := Same a v [s,t] ∧ (num v t:ℝ) = x+∑ i ∈ cut j, f i
  have start : R 0 a := ⟨.refl _,by simp [cut,initial]⟩
  have step (j) (lt : j<n) (v : Point S) (r' : R j v) :
      ∃ u, Runs p (inc t e) (v.set s j) u ∧ R (j+1) u := by
    let i := idx.symm ⟨j,lt⟩
    have pos : (idx i).val=j := by simp [i]
    have add : cut (j+1) = insert i (cut j) := by
      ext k
      have iff : k=i ↔ (idx k).val=j :=
        ⟨fun e => by rw [e,pos],fun h => idx.injective (Fin.ext (h.trans pos.symm))⟩
      simp [cut,iff];omega
    have prev : i ∉ cut j := by simp [cut,pos]
    have st := r'.1.set (s:=s) (by simp) (j:ℚ)
    have arg := read i _ st (by rw [Init.read_set,if_pos rfl,pos])
    have next : (val (v.set s j).mem (r t+e):ℝ) = x + ∑ k ∈ cut (j+1), f k := by
      change ((num (v.set s j) t+val (v.set s j).mem e:ℚ):ℝ) = _
      rw [Init.read_set,if_neg diff.symm,Rat.cast_add,arg,r'.2,add,sum_insert prev];ring
    exact sameSet (s:=t) st (by simp) (seriesSize D size wide widths _) room next
  obtain ⟨v,q,fr,total⟩ := iterate (s:=s) (R:=R) cnt fuel start step
  have all : cut n = univ := filter_true_of_mem fun i _ => (idx i).isLt
  exact ⟨v,q,fr,by rw [total,all]⟩

end FixedPoint.Online.Proof.Rational
