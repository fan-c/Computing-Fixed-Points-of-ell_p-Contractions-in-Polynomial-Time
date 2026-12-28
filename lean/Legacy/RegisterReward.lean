import Legacy.RegisterDensity

/-! Real instructions for one new interval density. The input slots
are the old density, a new pair of boundaries, and the arrays from the
sparse conditional law, partitions and previous profile reads. -/
noncomputable section
open Finset
namespace FixedPoint.Wire.Price
open Code Draft Draft.View

inductive Addr (J E A : Type) where
  | prev | low | high | minty
  | median (j : J)
  | weight (i : A)
  | coefficient (i : A) (j : J) (e : E)
  | lower (j : J) (e : E)
  | upper (j : J) (e : E)
  | height (j : J) (e : E)
  | mean (j : J) (e : E)
  | a (i : A) (j : J)
  | b (i : A) (j : J)

variable {J E A : Type} [Fintype J] [DecidableEq J] [Fintype E] [Fintype A]

def x : Code (Addr J E A) := calc2 .div (calc2 .add (read .low) (read .high)) (nat 2)
def cells (j : J) : Code (Addr J E A) := test (nat 1)
  (loop fun i : A => band (read (.a i j)) x (read (.b i j))) (nat 1) (nat 0)

def sideFee (l : Hyp J) (j : J) : Code (Addr J E A) :=
  if j = l.1 then
    if l.2 then test x (read (.median j)) (nat 1) (nat 0)
    else test x (read (.median j)) (nat 0) (nat 1)
  else nat 0

def magnitude (i : A) (j : J) (e : E) : Code (Addr J E A) :=
  calc2 .abs (read (.coefficient i j e)) (nat 0)

def residual (j : J) : Code (Addr J E A) :=
  loop fun e : E => calc2 .mul
    (loop fun i : A => calc2 .mul (read (.weight i)) (magnitude i j e))
    (calc2 .mul (read (.height j e)) (band (read (.lower j e)) x (read (.upper j e))))

def denominator : Code (Addr J E A) :=
  calc2 .add (calc2 .mul (nat 4) (read .minty))
    (calc2 .mul (nat 8) (loop fun i : A => calc2 .mul (read (.weight i))
      (loop fun j : J => loop fun e : E => calc2 .mul (magnitude i j e) (read (.mean j e)))))

def write (l : Hyp J) (j : J) : Code (Addr J E A) :=
  let total := calc2 .add (calc2 .add (cells j) (sideFee l j)) (calc2 .div (residual j) denominator)
  calc2 .mul (read .prev) (calc2 .add (nat 1) (calc2 .div total (nat 2)))

def fee (d e a : ℕ) := a*7 + e*(a*3+9) + a*(d*(e*3+1)+2) + 16

omit [DecidableEq J] [Fintype J] [Fintype E] in
theorem some_band (m : Addr J E A → ℝ) (j : J) :
    (cells j).eval m = flag (∃ i : A, m (.a i j) ≤ x.eval m ∧ x.eval m ≤ m (.b i j)) := by
  rw [cells,eval]
  simp only [eval,band_eq,Nat.cast_zero,Nat.cast_one]
  let p := fun i : A => m (.a i j) ≤ x.eval m ∧ x.eval m ≤ m (.b i j)
  by_cases h : ∃ i, p i
  · obtain ⟨i,hi⟩ := h
    have z := single_le_sum (s := univ) (f := fun i => flag (p i))
      (fun i _ => flag_nonneg _) (mem_univ i)
    dsimp only at z
    rw [flag_yes hi] at z
    exact (if_pos z).trans (flag_yes (show ∃ i, p i from ⟨i,hi⟩)).symm
  · push Not at h
    have f : (∑ i, flag (p i)) = 0 := sum_eq_zero fun i _ => flag_no (h i)
    exact (if_neg (show ¬1 ≤ ∑ i, flag (p i) by rw [f];norm_num)).trans
      (flag_no (show ¬∃ i, p i from fun ⟨i,g⟩ => h i g)).symm

theorem cost (l : Hyp J) (j : J) :
    (write (E := E) (A := A) l j).bill ≤ fee (Fintype.card J) (Fintype.card E) (Fintype.card A) := by
  have h : (sideFee (E := E) (A := A) l j).bill ≤ 3 := by
    unfold sideFee;split_ifs <;> simp [bill,x]
  simp only [write,cells,residual,denominator,magnitude,band,x,bill,sum_const,card_univ,
    smul_eq_mul,fee]
  ring_nf
  omega

variable {P : Problem J} {s : Scale (P.p-1) P.ζ} {b : State J} {w : View b}
  (t : w.Ticket s)

def ports (prev a z : ℝ) : Addr J s.Edge t.A → ℝ
  | .prev => prev
  | .low => a
  | .high => z
  | .minty => P.M
  | .median j => w.m j
  | .weight i => t.μ.w i
  | .coefficient i j e => t.c i j e
  | .lower j e => (w.C s j e).a
  | .upper j e => (w.C s j e).b
  | .height j e => w.height s j e
  | .mean j e => w.mean s j e
  | .a i j => w.v s j (t.k i j).castSucc
  | .b i j => w.v s j (t.k i j).succ

theorem side_eq (prev a z : ℝ) (j : J) :
    (sideFee t.label j).eval (ports t prev a z) = flag (t.other j ((a+z)/2)) := by
  simp only [sideFee,Ticket.other,side,flag]
  by_cases h : j = t.label.1
  · rw [if_pos h]
    subst j
    rcases Bool.eq_false_or_eq_true t.label.2 with u|u <;>
      rcases le_or_gt ((a+z)/2) (w.m t.label.1) with g|g <;>
      simp only [u,eval,ports,x,Op.act,Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat,
        ↓reduceIte,Bool.false_eq_true] <;>
      first | simp [g,not_lt.mpr g] | simp [g,not_le.mpr g]
  · simp [h,eval]

theorem execute (prev a z : ℝ) (j : J) :
    (write t.label j).eval (ports t prev a z) = prev*(1+t.reward j ((a+z)/2)/2) := by
  have u := some_band (ports t prev a z) j
  have v := side_eq t prev a z j
  simp only [write,eval,u,v,Op.act,ports,Nat.cast_one,Nat.cast_ofNat]
  simp only [residual,denominator,magnitude,band_eq,x,eval,Op.act,ports,Nat.cast_ofNat,
    Ticket.reward,Ticket.inc,Ticket.residual,Ej,Law.avg,cbar,error,Span.mem,Ticket.ν,Ticket.meanE,D]

end FixedPoint.Wire.Price
