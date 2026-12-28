import Machine.SimMap

namespace FixedPoint.Online.Proof
open Check Bits
variable {S : Type} {p : Env S} {a : Point S}
  {I : Type} [Fintype I] {d : ℕ}

/-- Exact LP byte layout after rational parsing, in arbitrary column order. -/
structure Columns (l : List ℚ) (perm : Fin (Fintype.card I) ≃ I)
    (v : I → Fin d → ℝ) (cost : I → ℝ) : Prop where
  length : l.length = 2 + Fintype.card I*(d+1)
  cols : part l 0 = Fintype.card I
  dim : part l 1 = d
  matrix : ∀ i j, (part l (2+i.val*d+j.val):ℝ) = v (perm i) j
  price : ∀ i, (part l (2+Fintype.card I*d+i.val):ℝ) = cost (perm i)

def balancedLP (v : I → Fin d → ℝ) (μ : Law I) :=
  ∀ j, μ.avg (fun i => v i j) = 0

structure Solution (l : List ℚ) (perm : Fin (Fintype.card I) ≃ I)
    (v : I → Fin d → ℝ) (cost : I → ℝ) (μ : Law I) : Prop where
  length : l.length = Fintype.card I
  mass : ∀ i, (part l i.val:ℝ) = μ.w (perm i)
  balance : balancedLP v μ
  basic : μ.Basic v
  optimal : ∀ ν, balancedLP v ν → μ.avg cost ≤ ν.avg cost

/-- Only makes a demand on feasible LPs. No uniform choice of tie-breaking
or bound on returned word lengths is required. -/
def BasicLaw (o : Service S) :=
  ∀ (b : S) {I : Type} [Fintype I] {d : ℕ} {l : List ℚ}
    {perm : Fin (Fintype.card I) ≃ I} {v : I → Fin d → ℝ} {cost : I → ℝ},
    Columns l perm v cost → (∃ μ, balancedLP v μ) →
      ∃ μ, Solution (o b ⟨.basic,l⟩).1 perm v cost μ

theorem list_fits {l : List ℚ} {w m : ℕ} (len : l.length = m) (bound : w ≤ p.W)
    (word : ∀ i : Fin m, Short w (part l i)) :
    ∀ v ∈ l, bitsOK p.W v := by
  intro v h
  obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem h
  have f := word ⟨i,len ▸ hi⟩
  simp only [part,List.getElem?_eq_getElem hi,Option.getD_some] at f
  exact fits f bound

theorem basic_step {l : List ℚ} {perm : Fin (Fintype.card I) ≃ I}
    {v : I → Fin d → ℝ} {cost : I → ℝ} {e : E} {b : Tariff.Size} {s r : ℕ}
    (law : BasicLaw p.o) (packet : Columns l perm v cost) (feas : ∃ μ, balancedLP v μ)
    (num : Fintype.card I ≤ b.H) (dim : d ≤ b.H)
    (entry : ∀ i j, Short (Bits.width b s r 4) (v i j))
    (bytes : Bits.width b s r 5 ≤ p.W) (space : 2+b.H*(b.H+1) ≤ p.K)
    (len : ⌊val a.mem e⌋₊ = 2+Fintype.card I*(d+1))
    (wire : data a.mem l.length = l) :
    let u := a.atCall p ⟨.basic,l⟩
    Runs p (.call .basic e) a u ∧ ∃ μ, Solution u.mem.reply perm v cost μ := by
  obtain ⟨μ,h⟩ := law a.backend packet feas
  have fit := cramer_size b s r v μ num (by simpa using dim) h.basic h.balance entry
  have u := (Nat.add_le_add_left (Nat.mul_le_mul num (Nat.add_le_add_right dim 1)) 2).trans space
  have y := Nat.le_mul_of_pos_right (Fintype.card I) (Nat.succ_pos d)
  refine ⟨Runs.call (l:=l) (len.trans packet.length.symm) (packet.length.le.trans u) wire
    (h.length.le.trans (y.trans ((Nat.le_add_left _ 2).trans u))) (list_fits (p:=p) h.length bytes ?_),μ,h⟩
  intro i
  rw [h.mass]
  exact fit (perm i)

end FixedPoint.Online.Proof
