import Machine.NumSigned

noncomputable section
namespace FixedPoint.Online.Proof.Rational
open Bits Cells Selection RatGame
variable {S : Type} {p : Env S} {a v u : Point S} {m n i j k w : ℕ}
  {b : Tariff.Size} {D : Band b} {x y r₀ : ℝ}

theorem shortNat {l : ℕ} (D : Band b) (h : n ≤ b.H) : Short (D.W l) n :=
  (shortInt (intN n) ((abs_of_nonneg (by positivity)).le.trans (bitNat _))).up (h.trans (D.base _))

theorem shortLit {l : ℕ} (D : Band b) (h : n ≤ 1024) : Short (D.W l) n :=
  shortNat D (h.trans b.ample)

theorem shortPow {l : ℕ} (d : Short (D.W l) x) (h : n ≤ b.H) : Short (D.W (l+1)) (x^n) := by
  refine (d.pow n).up (le_trans ?_ (enlarge D l))
  rw [mul_comm]
  exact (Nat.mul_le_mul h (show D.W l ≤ 64*D.W l+64 by omega)).trans (by omega)

theorem shortAdd {l : ℕ} (d : Short (D.W l) x) (e : Short (D.W l) y) :
    Short (D.W (l+1)) (x+y) := (d.add e).up (le_trans (by omega) (enlarge D l))

theorem shortMul {l : ℕ} (d : Short (D.W l) x) (e : Short (D.W l) y) :
    Short (D.W (l+1)) (x*y) := (d.mul e).up (le_trans (by omega) (enlarge D l))

theorem shortSeriesTerm {l : ℕ} (f : Short (D.W l) r₀) (arg : Short (D.W l) x)
    (h : n+1 ≤ b.H) :
    Short (D.W (l+1)) (Taylor.b r₀ (-1) n * x^n) := by
  let W := D.W l
  have bound (k) (hk : k ≤ n) : Short (k*(3*W+2)) (Taylor.b r₀ (-1) k) := by
    induction k with
    | zero => rw [Taylor.b,zero_mul];exact Bits.one
    | succ k ih =>
      have c : Short W k := shortNat D (by omega)
      have d : Short W ((k:ℝ)+1) := by rw [← Nat.cast_succ];exact shortNat D (by omega)
      rw [Taylor.b]
      refine ((((f.sub c).mul Bits.one.neg).mul (ih (by omega))).div d).up ?_
      unfold W
      rw [Nat.succ_mul k]
      omega
  refine ((bound n le_rfl).mul (arg.pow n)).up (le_trans ?_ (enlarge D l))
  rw [mul_comm (D.W l) n,← mul_add]
  exact (Nat.mul_le_mul (Nat.le_of_succ_le h)
    (show 3*W+2+D.W l ≤ 64*D.W l+64 by unfold W;omega)).trans (by omega)

theorem shortSeries {l : ℕ} (f : Short (D.W l) r₀) (arg : Short (D.W l) x)
    (h : n+1 ≤ b.H) : Short (D.W (l+2)) (Taylor.P r₀ (-1) n x) := by
  unfold Taylor.P
  refine (Short.sum _ _ (fun i hi => shortSeriesTerm f arg
    ((show i+1 ≤ n+1 from Finset.mem_range.mp hi).trans h))).up
    (le_trans ?_ (enlarge D (l+1)))
  rw [Finset.card_range]
  exact (Nat.mul_le_mul h (show D.W (l+1)+1 ≤ 64*D.W (l+1)+64 by omega)).trans (by omega)

def seriesKeys := ["arg","series","term","deg"]
def seriesBody := block [
    set "term" (r "term"*(r "deg"-r "frac")*r "arg"/(r "deg"+1)),inc "series" (r "term")]

theorem seriesRun {e : E} {l : ℕ}
    (degree : num a "M" = m) (frac : (num a "frac":ℝ) = r₀) (arg : (val a.mem e:ℝ) = x)
    (fw : Short (D.W l) r₀) (aw : Short (D.W l) x) (len : m+7 ≤ b.H)
    (fuel : b.H ≤ p.K) (room : D.W (l+2) ≤ p.W) :
    ∃ v, Runs p (Finite.series e) a v ∧ Same a v seriesKeys ∧
      (num v "series":ℝ) = Taylor.P r₀ (-1) (m+6) x := by
  let z := ((a.set "arg" (val a.mem e)).set "series" 1).set "term" 1
  let R (i : ℕ) (v : Point S) := Same a v seriesKeys ∧ (num v "arg":ℝ) = x ∧
    (num v "term":ℝ) = Taylor.b r₀ (-1) i * x^i ∧
    (num v "series":ℝ) = Taylor.P r₀ (-1) i x
  have init : R 0 z := by
    refine ⟨(((Same.refl _).set (s:="arg") (by decide) _).set (s:="series") (by decide) _).set
      (by decide) _,arg,?_,?_⟩
    · rw [show num z "term" = 1 from rfl];simp [Taylor.b]
    · rw [show num z "series" = 1 from rfl];simp [Taylor.P,Taylor.b]
  have count : ⌊val z.mem (r "M"+6)⌋₊ = m+6 := by
    change ⌊num a "M"+6⌋₊ = _
    rw [degree,← Nat.cast_ofNat (n:=6),← Nat.cast_add,Nat.floor_natCast]
  have body (i : ℕ) (hi : i < m+6) (v : Point S) (h : R i v) :
      ∃ y, Runs p seriesBody (v.set "deg" i) y ∧ R (i+1) y := by
    obtain ⟨fr,y,t,s⟩ := h
    let q := num v "term" * ((i:ℚ)-num v "frac")*num v "arg"/((i:ℚ)+1)
    let u := num v "series"+q
    have value : (q:ℝ) = Taylor.b r₀ (-1) (i+1)*x^(i+1) := by
      unfold q
      rw [Rat.cast_div,Rat.cast_mul,Rat.cast_mul,Rat.cast_sub,Rat.cast_natCast,Rat.cast_add,
        Rat.cast_natCast,Rat.cast_one,t,fr.num _ (by decide),frac,y,Taylor.b,pow_succ]
      ring
    have total : (u:ℝ) = Taylor.P r₀ (-1) (i+1) x := by
      unfold u;rw [Rat.cast_add,s,value,Taylor.P_succ]
    have A : bitsOK p.W q := by
      apply fits _ ((D.mono (show l+1 ≤ l+2 by omega)).trans room)
      rw [value];exact shortSeriesTerm fw aw (by omega)
    have B : bitsOK p.W u := by
      apply fits _ room
      rw [total];exact shortSeries fw aw (by omega)
    let o := ((v.set "deg" i).set "term" q).set "series" u
    have run : Runs p seriesBody (v.set "deg" i) o :=
      .cons (.set rfl A) (.cons (.set rfl B) .skip)
    exact ⟨o,run,((fr.set (s:="deg") (by decide) _).set
      (s:="term") (by decide) _).set (by decide) _,y,value,total⟩
  obtain ⟨v,run,f,_,_,answer⟩ := iterate (s:="deg") (R:=R) count
    (le_trans (by omega : m+6 ≤ b.H) fuel) init body
  have ok : bitsOK p.W (val a.mem e) := fits (arg.symm ▸ aw) ((D.mono (by omega)).trans room)
  exact ⟨v,.cons (.set rfl ok) (.cons (.set rfl (fit_one _)) (.cons
    (.set rfl (fit_one _)) (run.cons .skip))),f,answer⟩

end FixedPoint.Online.Proof.Rational
