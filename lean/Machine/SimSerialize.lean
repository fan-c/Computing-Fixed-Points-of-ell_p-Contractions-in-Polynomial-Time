import Machine.SimLayout

namespace FixedPoint.Online.Proof.Cells
variable {S : Type} {a b c : Point S} {p : Env S} {d n l j i : ℕ}
def wire (a : Point S) (i : ℕ) := cell a "1/wire" i 0
def price (a : Point S) (i : ℕ) := cell a "1/cost" i 0
def balance (a : Point S) (i j : ℕ) := cell a "2/balance" i j
def record (a : Point S) (i : ℕ) (v : ℚ) := a.write ⟨"1/wire",i,0,0⟩ v

def matrixCell := send (2+r "a"*r "d"+r "j") (at₂ "balance" (r "a") (r "j"))
def priceCell := send (2+r "col"*r "d"+r "a") (at₁ "cost" (r "a"))
def oneRow := block [times "j" (r "d") matrixCell, priceCell]

theorem wire_record {q : ℚ} :
    wire (record a j q) i = if i = j then q else wire a i := by
  simp [wire,record,afterWrite]

structure Fixed (a b : Point S) : Prop where
  same : FrameEq a.mem.heap b.mem.heap
  time : num b "remain" = num a "remain"

theorem Fixed.refl (a : Point S) : Fixed a a := ⟨.refl _,rfl⟩
theorem Fixed.trans (f : Fixed a b) (g : Fixed b c) : Fixed a c :=
  ⟨f.same.trans g.same,g.time.trans f.time⟩
theorem Fixed.wire {q : ℚ} (f : Fixed a b) : Fixed a (record b i q) :=
  ⟨f.same.trans (privateWrite _ (by simp [Protected]) _ _ _),f.time⟩
theorem Fixed.index (f : Fixed a b) : Fixed a (b.set "a" i) :=
  ⟨f.same.trans (privateSet _ (by simp [Protected]) _),f.time⟩
theorem Fixed.coord (f : Fixed a b) : Fixed a (b.set "j" j) :=
  ⟨f.same.trans (privateSet _ (by simp [Protected]) _),f.time⟩
theorem Fixed.dim (f : Fixed a b) : num b "d" = num a "d" :=
  f.same _ (by simp [Protected]) _ _
theorem Fixed.cols (f : Fixed a b) : num b "col" = num a "col" :=
  f.same _ (by simp [Protected]) _ _
theorem Fixed.price (f : Fixed a b) : Cells.price b i = Cells.price a i :=
  f.same _ (by simp [Protected]) _ _
theorem Fixed.balance (f : Fixed a b) : Cells.balance b i j = Cells.balance a i j :=
  f.same _ (by simp [Protected]) _ _

structure Copied (a b : Point S) (i d j : ℕ) : Prop where
  stable : Fixed a b
  row : num b "a" = i
  old : ∀ k, k < 2+i*d ∨ 2+i*d+j ≤ k → wire b k = wire a k
  values : ∀ k, k < j → wire b (2+i*d+k) = balance a i k

theorem oneCell (g : Copied a b i d j) (dim : num a "d" = d)
    (word : bitsOK p.W (balance a i j)) :
    ∃ v, Runs p matrixCell (b.set "j" j) v ∧ Copied a v i d (j+1) := by
  have ad : ⌊val (b.set "j" j).mem (2+r "a"*r "d"+r "j")⌋₊ = 2+i*d+j := by
    change ⌊(2:ℚ)+num b "a"*num b "d"+j⌋₊ = _
    rw [g.row,g.stable.dim,dim]
    exact (congrArg (fun q : ℚ => ⌊q⌋₊) (show (2:ℚ)+i*d+j = ↑(2+i*d+j:ℕ)
      by push_cast;rfl)).trans (Nat.floor_natCast _)
  have v : val (b.set "j" j).mem (at₂ "balance" (r "a") (r "j")) = balance a i j := by
    change balance b ⌊num b "a"⌋₊ ⌊(j:ℚ)⌋₊ = _
    rw [g.row,Nat.floor_natCast,Nat.floor_natCast,g.stable.balance]
  refine ⟨record (b.set "j" j) (2+i*d+j) (balance a i j),Runs.put ad rfl rfl v word,
    g.stable.coord.wire,g.row,?_,?_⟩
  · intro k h
    rw [wire_record,if_neg (by omega)]
    exact g.old k (by omega)
  · intro k h
    rw [wire_record]
    split
    · rw [show k = j by omega]
    · exact g.values k (by omega)

theorem rowCopy (i : ℕ) (dim : num a "d" = d) (lim : d ≤ p.K)
    (fit : ∀ j, j < d → bitsOK p.W (balance a i j)) :
    ∃ v, Runs p (times "j" (r "d") matrixCell) (a.set "a" i) v ∧ Copied a v i d d := by
  have count : ⌊val (a.set "a" i).mem (r "d")⌋₊ = d := by
    change ⌊num a "d"⌋₊ = _
    rw [dim,Nat.floor_natCast]
  refine iterate (R:=fun j b => Copied a b i d j) count lim
    ⟨(Fixed.refl _).index,rfl,fun _ _ => rfl,by simp⟩ ?_
  intro j hj b z
  exact oneCell z dim (fit j hj)

theorem endRow (h : Copied a b i d d) (dim : num a "d" = d)
    (count : num a "col" = n) (fit : bitsOK p.W (price a i)) :
    Runs p priceCell b (record b (2+n*d+i) (price a i)) := by
  apply Runs.put _ rfl rfl _ fit
  · change ⌊(2:ℚ)+num b "col"*num b "d"+num b "a"⌋₊ = _
    rw [h.stable.cols,h.stable.dim,h.row,count,dim]
    exact (congrArg (fun q : ℚ => ⌊q⌋₊) (show (2:ℚ)+n*d+i = ↑(2+n*d+i:ℕ)
      by push_cast;rfl)).trans (Nat.floor_natCast _)
  · change price b ⌊num b "a"⌋₊ = _
    rw [h.row,Nat.floor_natCast,h.stable.price]

end FixedPoint.Online.Proof.Cells
