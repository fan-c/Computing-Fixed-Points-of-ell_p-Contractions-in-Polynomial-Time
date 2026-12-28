import Machine.BitEncoding

/-! Every scalar visit pays for a tape access, a possible comparison
and a reduced rational operation. The counts here include loads.
A floor or ceiling uses one integer division of the rational word.
A partial reduction never needs a larger word than the full budget. -/
noncomputable section
open Finset
namespace FixedPoint.Bits
open Tariff
variable {b : Size} {R : Ports} {n m u w W : ℕ} {x : ℝ} {P : Ports → Type}

structure Count (n : ℕ) where
  used : ℕ
  bound : used ≤ n

def Count.up (v : Count n) (h : n ≤ m) : Count m := ⟨v.used,v.bound.trans h⟩

theorem partSum {I : Type} {f : I → ℝ} {s : Finset I}
    (r : fits R w) (h : b.H ≤ w) (v : ∀ i ∈ s, Steps b R (f i) n)
    (t : Finset I) (e : t ⊆ s) :
    Short (w*(s.card*(n+2)+1)^2) (∑ i ∈ t, f i) := by
  have f' := Short.sum t f fun i hi => scalar (v i (e hi)) r h
  exact f'.up ((Nat.mul_le_mul_right _ (card_le_card e)).trans (sm w n _ (b.pos.trans_le h)))

theorem partPower (r : fits R w) (h : b.H ≤ w) (v : Steps b R x n)
    {i t : ℕ} (a : n*i ≤ t) (c : n+2*i+1 ≤ t) (z : m ≤ i) :
    Short (w*(t+1)^2) (x^m) := by
  apply ((scalar v r h).pow _).up
  rw [mul_assoc]
  exact Nat.mul_le_mul_left _ ((Nat.mul_le_mul_left _ z).trans (pw n i t a c))

/-- Each call to the visitor supplies a proof of the encoded result.
The two children of a binary operation contribute their own visits.
For loops, count all multiplies/adds and the control increments. -/
structure Visit (W n : ℕ) (x : ℝ) where
  bill : Count (2*n+1)
  saved : encoded W x

def scalarBill (a : Steps b R x n) (r : fits R w) (h : b.H ≤ w)
    (limit : w*(n+1)^2 ≤ W) : Visit W n x := by
  have save := encode ((scalar a r h).up limit)
  induction a with
  | load _ => exact ⟨⟨1,by decide⟩,save⟩
  | digit _ _ => exact ⟨⟨1,by decide⟩,save⟩
  | index _ _ => exact ⟨⟨2*b.H+2,by omega⟩,save⟩
  | binary _ a c f g =>
    have u := (f (le_trans (by gcongr;omega) limit) (encode ((scalar a r h).up
      (le_trans (by gcongr;omega) limit)))).bill
    have v := (g (le_trans (by gcongr;omega) limit) (encode ((scalar c r h).up
      (le_trans (by gcongr;omega) limit)))).bill
    exact ⟨⟨u.used+v.used+1,by have := u.bound;have := v.bound;omega⟩,save⟩
  | @branch p t x n a _ _ f y z =>
    let u := (f (le_trans (by gcongr;omega) limit) (encode ((scalar a r h).up
      (le_trans (by gcongr;omega) limit)))).bill
    let v := if ht : ((a.execute (memory r)).val = 1)
      then (y (by simpa [Meter.same,flag] using ht) (le_trans (by gcongr;omega) limit) save).bill
      else (z (fun e => ht (by simp [Meter.same,flag,e])) (le_trans (by gcongr;omega) limit) save).bill
    exact ⟨⟨u.used+v.used+1,by have := u.bound;have := v.bound;omega⟩,save⟩
  | pad _ _ f =>
    let u := (f (le_trans (by gcongr) limit) save).bill
    exact ⟨u.up (by omega),save⟩
  | sum s f n body y =>
    let aux (i : ↥s) : Count (2*n+1) := by
      have g := Nat.le_mul_of_pos_left (n+2) (card_pos.mpr (show s.Nonempty from ⟨i,i.property⟩))
      have e : w*(n+1)^2 ≤ W := le_trans (by gcongr;omega) limit
      exact (y i i.property e (encode ((scalar (body i i.property) r h).up e))).bill
    refine ⟨⟨(∑ i : ↥s, ((aux i).used+2))+1,?_⟩,save⟩
    have g := sum_le_sum (s:=univ) fun i _ => Nat.add_le_add_right (aux i).bound 2
    rw [sum_const,card_univ,Fintype.card_coe,smul_eq_mul] at g
    nlinarith
  | power a d y =>
    let u := (y (le_trans (by gcongr;omega) limit) (encode ((scalar a r h).up
      (le_trans (by gcongr;omega) limit)))).bill
    exact ⟨⟨u.used+2*d+1,by have := u.bound;omega⟩,save⟩
  | @raised _ n m i a c y z =>
    let u := (y (le_trans (by gcongr;omega) limit) (encode ((scalar a r h).up
      (le_trans (by gcongr;omega) limit)))).bill
    let v := (z (le_trans (by gcongr;omega) limit) (encode ((scalar c r h).up
      (le_trans (by gcongr;omega) limit)))).bill
    exact ⟨⟨u.used+v.used+3*i,by have := u.bound;have := v.bound;omega⟩,save⟩
  | @rounding x _ a up h₀ y =>
    let u := (y (le_trans (by gcongr;omega) limit) (encode ((scalar a r h).up
      (le_trans (by gcongr;omega) limit)))).bill
    have pos : 1 ≤ (Binary.run up x b.H).ops := by
      rw [Binary.run,Binary.seek]
      have z : 1 ≤ (Binary.probe up x 1).ops := by cases up <;> simp [Binary.probe,Scalar.bind]
      exact z.trans (Nat.le_add_right _ _)
    exact ⟨⟨u.used+1,by have := u.bound;omega⟩,save⟩

def tableBill (a : Batch b R n P) (r : fits R w) (h : b.H ≤ w)
    (limit : w*(n+1)^2 ≤ W) : Count (2*n) := by
  induction a with
  | scalar x =>
    let v := (scalarBill x r h (le_trans (by gcongr;omega) limit)).bill
    exact ⟨v.used+1,by have := v.bound;omega⟩
  | both _ _ f g =>
    let u := f (le_trans (by gcongr;omega) limit)
    let v := g (le_trans (by gcongr;omega) limit)
    exact ⟨u.used+v.used,by have := u.bound;have := v.bound;omega⟩
  | @many I inst n P _ y =>
    let aux (i : I) : Count (2*n) := by
      haveI : Nonempty I := ⟨i⟩
      have := Nat.le_mul_of_pos_left (n+1) (Fintype.card_pos (α:=I))
      exact y i (le_trans (by gcongr;omega) limit)
    refine ⟨∑ i, ((aux i).used+2),?_⟩
    have g := sum_le_sum (s:=univ) fun i _ => Nat.add_le_add_right (aux i).bound 2
    rw [sum_const,card_univ,smul_eq_mul] at g
    nlinarith
  | weaken _ _ y => exact y limit
  | pad _ _ y => exact (y (le_trans (by gcongr) limit)).up (by omega)

end FixedPoint.Bits
