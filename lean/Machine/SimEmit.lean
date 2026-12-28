import Machine.SimSerialize

namespace FixedPoint.Online.Proof.Cells
variable {S : Type} {a b : Point S} {p : Env S} {d n i : ℕ}

structure Serialized (a b : Point S) (n d i : ℕ) : Prop where
  stable : Fixed a b
  cols : wire b 0 = n
  dim : wire b 1 = d
  rows : ∀ k, k < i → ∀ j, j < d → wire b (2+k*d+j) = balance a k j
  prices : ∀ k, k < i → wire b (2+n*d+k) = price a k

theorem preceding {j k : ℕ} (h : k < i) (g : j < d) : 2+k*d+j < 2+i*d := by
  have v := Nat.mul_le_mul_right d h
  rw [Nat.succ_mul] at v
  omega

theorem appendRow (start : Serialized a b n d i) (hi : i < n)
    (count : num a "col" = n) (dim : num a "d" = d) (lim : d ≤ p.K)
    (f : ∀ j, j < d → bitsOK p.W (balance a i j)) (g : bitsOK p.W (price a i)) :
    ∃ u, Runs p oneRow (b.set "a" i) u ∧ Serialized a u n d (i+1) := by
  have ds := start.stable.dim.trans dim
  have cs := start.stable.cols.trans count
  obtain ⟨v,copy,copied⟩ := rowCopy (a:=b) (p:=p) i ds lim
    (by intro j hj;rw [start.stable.balance];exact f j hj)
  have end' := endRow (p:=p) copied ds cs (by rw [start.stable.price];exact g)
  have width := Nat.mul_le_mul_right d hi
  rw [Nat.succ_mul] at width
  refine ⟨_,copy.cons (end'.cons Runs.skip),start.stable.trans copied.stable.wire,?_,?_,?_,?_⟩
  · rw [wire_record,if_neg (by omega),copied.old 0 (by omega),start.cols]
  · rw [wire_record,if_neg (by omega),copied.old 1 (by omega),start.dim]
  · intro k hk j hj
    have bnd := preceding (show k < n by omega) hj
    rw [wire_record,if_neg (by omega)]
    by_cases eq : k = i
    · subst k
      rw [copied.values _ hj,start.stable.balance]
    · have before := preceding (show k < i by omega) hj
      rw [copied.old _ (Or.inl before),start.rows _ (by omega) _ hj]
  · intro k hk
    rw [wire_record]
    split
    · rw [show k = i by omega,start.stable.price]
    · rw [copied.old _ (Or.inr (by omega)),start.prices _ (by omega)]

theorem emit (count : num a "col" = n) (dim : num a "d" = d) (room : n ≤ p.K)
    (lim : d ≤ p.K) (nw : n ≤ p.W) (dw : d ≤ p.W)
    (f : ∀ i, i < n → ∀ j, j < d → bitsOK p.W (balance a i j))
    (g : ∀ i, i < n → bitsOK p.W (price a i)) :
    ∃ b, Front p Walk.emitLP a b ∧ Serialized a b n d n := by
  let m := record a 0 n
  let v := record m 1 d
  have first : Runs p (send 0 (r "col")) a m := Runs.put rfl rfl rfl count (fit_nat nw)
  have second : Runs p (send 1 (r "d")) m v := Runs.put rfl rfl rfl dim (fit_nat dw)
  have initial : Serialized a v n d 0 := ⟨(Fixed.refl a).wire.wire,rfl,rfl,by simp,by simp⟩
  have len : ⌊val v.mem (r "col")⌋₊ = n := by
    rw [reg,initial.stable.cols,count,Nat.floor_natCast]
  obtain ⟨b,h,y⟩ := iterate (c:=oneRow) (s:="a") (R:=fun i b => Serialized a b n d i)
    len room initial (fun i hi _ u => appendRow u hi count dim lim (f i hi) (g i hi))
  exact ⟨b,.cons first (.cons second (.cons h .nil)),y⟩

theorem readPacket {i l : ℕ} (h : i < l) :
    Check.part (data b.mem l) i = wire b i := by
  simp [Check.part,data,wire,cell,h]

theorem columns {I : Type} [Fintype I] {perm : Fin (Fintype.card I) ≃ I}
    {v : I → Fin d → ℝ} {cost : I → ℝ}
    (code : Serialized a b (Fintype.card I) d (Fintype.card I))
    (matrix : ∀ i j, (balance a i.val j.val:ℝ) = v (perm i) j)
    (obj : ∀ i, (price a i.val:ℝ) = cost (perm i)) :
    Columns (data b.mem (2+Fintype.card I*(d+1))) perm v cost where
  length := by simp [data]
  cols := by rw [readPacket (by omega),code.cols]
  dim := by rw [readPacket (by omega),code.dim]
  matrix := by
    intro i j
    have l := preceding i.isLt j.isLt
    rw [readPacket (by rw [Nat.mul_succ];omega),code.rows _ i.isLt _ j.isLt]
    exact matrix i j
  price := by
    intro i
    rw [readPacket (by rw [Nat.mul_succ];omega),code.prices _ i.isLt]
    exact obj i

end FixedPoint.Online.Proof.Cells
