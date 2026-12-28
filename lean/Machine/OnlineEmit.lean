import Machine.OnlineRead

namespace FixedPoint.Online
open Bits Tariff
variable {m : Mem} {b w : ℕ}

def Within (m : Mem) (b : ℕ) := ∀ x ∈ records m, Short b x

theorem Within.lookup (h : Within m b) {i : ℕ} {x : ℚ}
    (e : (records m)[i]? = some x) : Short b x := by
  obtain ⟨_,rfl⟩ := List.getElem?_eq_some_iff.mp e
  exact h _ (List.getElem_mem _)

theorem fromGuard {W : ℕ} {q : ℚ} (h : bitsOK W q) : Short (2*W+5) q := by
  apply Short.ofCode
  simp only [bitsOK,decide_eq_true_eq,Nat.log2_eq_log_two] at h
  unfold word digits;omega

theorem digitBound {q : ℚ} (h : Short b q) (up : Bool) :
    TM.roundQ up q ≤ 2^b := by
  have t : (q:ℝ) ≤ (2:ℝ)^b := by
    obtain ⟨D,⟨i,rfl⟩,p,_,_,u⟩ := h
    have v : (1:ℤ) ≤ i := by exact Int.add_one_le_of_lt (by exact_mod_cast p)
    have z : (1:ℝ) ≤ i := by exact_mod_cast v
    apply (le_abs_self _).trans
    apply le_trans _ u
    rw [abs_mul,abs_of_pos p]
    exact le_mul_of_one_le_left (abs_nonneg _) z
  have c : ⌈(q:ℝ)⌉₊ ≤ 2^b := by rw [Nat.ceil_le];simpa
  rw [TM.roundQ_cast,Binary.want]
  split
  · exact c
  · exact (Nat.floor_le_ceil _).trans c

theorem val_bound (h : Within m b) (e : E) : Short ((b+1)*nodes e) (val m e) := by
  induction e with
  | lit n =>
    simp only [nodes,val,Rat.cast_natCast]
    exact (small (Nat.lt_two_pow_self (n:=n)).le).up
      ((Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)))
  | get a i j k =>
    have z := h.lookup (locate_get (address m a i j k) m)
    exact z.up (by rw [nodes];have := Nat.le_mul_of_pos_right (b+1) (show 0 < nodes i+nodes j+nodes k+5 by omega);omega)
  | reply i =>
    have z := h.lookup (answer_get ⌊val m i⌋₊ m)
    exact z.up (by rw [nodes];have := Nat.le_mul_of_pos_right (b+1) (show 0 < nodes i+2 by omega);omega)
  | op o x y a c =>
    rw [val,TM.opQ_cast]
    exact (a.bin c o).up (by simp only [nodes,mul_add,mul_one];omega)
  | round u x a =>
    rw [val,Rat.cast_natCast]
    exact (small (digitBound a u)).up (by rw [nodes,mul_add];omega)

theorem simulate (h : Within m b) (e : E) (size : (b+1)*nodes e ≤ w)
    (s : List ℚ) (t : List TM.Packet) :
    TM.run w (emit m w e) ⟨image w m,s,t⟩ = some ⟨image w m,val m e :: s,t⟩ := by
  induction e generalizing s with
  | lit n =>
    have v := TM.fitsWord ((val_bound h (.lit n)).up size)
    rw [val] at v
    simp [emit,TM.run,TM.step,TM.push,v,val]
  | get a i j k =>
    have u := (val_bound h (.get a i j k)).up size
    have v := TM.fitsWord u
    have f := binary_read (locate_get (address m a i j k) m) u
    change TM.read w _ (image w m) = some (val m (.get a i j k)) at f
    simp only [emit,TM.run,TM.step,TM.push,f,Option.bind_eq_bind,Option.bind_some,v,↓reduceIte]
  | reply i =>
    have u := (val_bound h (.reply i)).up size
    have v := TM.fitsWord u
    have f := binary_read (answer_get ⌊val m i⌋₊ m) u
    change TM.read w _ (image w m) = some (val m (.reply i)) at f
    simp only [emit,TM.run,TM.step,TM.push,f,Option.bind_eq_bind,Option.bind_some,v,↓reduceIte]
  | op o x y a c =>
    have v := TM.fitsWord ((val_bound h (.op o x y)).up size)
    simp only [nodes,mul_add] at size
    have A := a (by omega) s
    have B := c (by omega) (val m x::s)
    rw [val] at v
    simp [emit,TM.run_app,A,B,TM.run,TM.step,TM.push,v,val]
  | round u x a =>
    have v := TM.fitsWord ((val_bound h (.round u x)).up size)
    simp only [nodes,mul_add] at size
    have A := a (by omega) s
    rw [val] at v
    simp [emit,TM.run_app,A,TM.run,TM.step,TM.push,v,val]

end FixedPoint.Online
