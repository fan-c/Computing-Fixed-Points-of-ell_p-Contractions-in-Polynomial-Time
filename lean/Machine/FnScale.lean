import Machine.FnPow

noncomputable section
namespace FixedPoint.Online.Proof.Rational
open Bits Cells Selection RatGame
variable {S : Type} {p : Env S} {a v u : Point S} {m n i j k w : ℕ}
  {b : Tariff.Size} {D : Band b} {x y r₀ : ℝ}

def half (r₀ : ℝ) (m : ℕ) := Taylor.P r₀ (-1) (m+6) (1/2)
def test := lt (r "unit") (1/2)
def tick := block [set "pw" (r "pw"*r "halfSeries"),set "unit" (2*r "unit"),inc "taken" 1]
def powerKeys := ["unit","pw","powerBase","powerExp","powerStep","taken","scale",
  "arg","series","term","deg"]
structure Prepared (a : Point S) (r₀ : ℝ) (m : ℕ) : Prop where
  degree : num a "M" = m
  frac : (num a "frac":ℝ) = r₀
  h : (num a "halfSeries":ℝ) = half r₀ m

structure Step (a v : Point S) (r₀ x : ℝ) (m n i k : ℕ) : Prop where
  same : Same a v powerKeys
  taken : num v "taken" = i
  unit : (num v "unit":ℝ) = 2^i*x
  value : (num v "pw":ℝ) = x^n * half r₀ m ^ i
  correct : (num v "pw":ℝ) * fraction r₀ m k (num v "unit") =
    x^n * fraction r₀ m m x

theorem smallHalf {l : ℕ} (fw : Short (D.W l) r₀) (len : m+7 ≤ b.H) :
    Short (D.W (l+2)) (half r₀ m) :=
  shortSeries fw (by
    have s : Short (D.W l) (2:ℝ) := by simpa using shortLit (n:=2) (l:=l) D (by decide)
    rw [one_div];exact s.inv) len

theorem smallUnit {l : ℕ} (xw : Short (D.W l) x) (lt : i ≤ b.H) :
    Short (D.W (l+2)) (2^i*x) := by
  have s : Short (D.W l) (2:ℝ) := by simpa using shortLit (n:=2) (l:=l) D (by decide)
  exact shortMul (shortPow s lt) (xw.up (D.mono (by omega)))

theorem smallPw {l : ℕ} (fw : Short (D.W l) r₀) (xw : Short (D.W l) x)
    (len : m+7 ≤ b.H) (cnt : n ≤ b.H) (lt : i ≤ b.H) :
    Short (D.W (l+4)) (x^n * half r₀ m ^ i) :=
  shortMul ((shortPow xw cnt).up (D.mono (by omega))) (shortPow (smallHalf fw len) lt)

theorem advance {l : ℕ} (src : Prepared a r₀ m) (fw : Short (D.W l) r₀)
    (xw : Short (D.W l) x) (len : m+7 ≤ b.H) (cnt : n ≤ b.H)
    (room : D.W (l+4) ≤ p.W) (hi : i < m) (st : Step a v r₀ x m n i (k+1))
    (low : (num v "unit":ℝ) < 1/2) :
    ∃ y, Runs p tick (v.set "scale" i) y ∧ Step a y r₀ x m n (i+1) k := by
  let f := num v "pw"*num v "halfSeries"
  let t := 2 * num v "unit"
  have e : (f:ℝ) = (num v "pw":ℝ) * half r₀ m := by
    unfold f;rw [Rat.cast_mul,st.same.num "halfSeries" (by decide),src.h]
  have d : (t:ℝ) = 2 * (num v "unit":ℝ) := by unfold t;push_cast;rfl
  have ef : (f:ℝ) = x^n * half r₀ m ^ (i+1) := by rw [e,st.value,pow_succ,mul_assoc]
  have dt : (t:ℝ) = 2^(i+1)*x := by rw [d,st.unit,pow_succ'];ring
  have A : bitsOK p.W f := by
    apply fits _ room;rw [ef];exact smallPw fw xw len cnt (by omega)
  have B : bitsOK p.W t := by
    apply fits _ ((D.mono (show l+2 ≤ l+4 by omega)).trans room)
    rw [dt];exact smallUnit xw (by omega)
  let y := (((v.set "scale" i).set "pw" f).set "unit" t).set "taken" (i+1:ℕ)
  have h : Runs p tick (v.set "scale" i) y := by
    have c : i+1 ≤ p.W := le_trans (by omega : i+1 ≤ b.H) ((D.base _).trans room)
    refine .cons (.set rfl A) (.cons (.set rfl B) (.cons (.set ?_ (fit_nat (p:=p) c)) .skip))
    change num v "taken"+1 = _
    rw [st.taken,Nat.cast_succ]
  refine ⟨y,h,(((st.same.set (s:="scale") (by decide) _).set (s:="pw") (by decide) _).set
    (s:="unit") (by decide) _).set (by decide) _,rfl,dt,ef,?_⟩
  change (f:ℝ) * fraction r₀ m k t = _
  rw [e,d,← st.correct,fraction,if_neg (not_le.mpr low),mul_assoc]
  rfl

theorem scaleRun {l : ℕ} (src : Prepared a r₀ m) (fw : Short (D.W l) r₀)
    (xw : Short (D.W l) x) (len : m+7 ≤ b.H) (cnt : n ≤ b.H)
    (room : D.W (l+4) ≤ p.W) (k : ℕ) (rem : i+k=m) (st : Step a v r₀ x m n i k) :
    ∃ y j t, (∀ s, Path p (.iter "scale" i k test tick::s) v s y) ∧ j+t=m ∧
      Step a y r₀ x m n j t ∧ (t=0 ∨ 1/2 ≤ (num y "unit":ℝ)) := by
  induction k generalizing i v with
  | zero => exact ⟨v,i,0,fun _ => .internal rfl rfl rfl .refl,rem,st,Or.inl rfl⟩
  | succ k ih =>
    have e : val (push v.mem ⟨"scale",0,0,0⟩ i) test = 1 ↔ (num v "unit":ℝ) < 1/2 := by
      change (if num v "unit" < 1/2 then (1:ℚ) else 0) = 1 ↔ _
      have t : num v "unit" < 1/2 ↔ (num v "unit":ℝ) < 1/2 := by
        rw [← Rat.cast_lt (K:=ℝ),Rat.cast_div,Rat.cast_one,Rat.cast_ofNat]
      rw [← t];simp
    rcases lt_or_ge (num v "unit":ℝ) (1/2) with l|l
    · have go := e.mpr l
      obtain ⟨z,h,f⟩ := advance src fw xw len cnt room (by omega) st l
      obtain ⟨y,j,t,tail,rest⟩ := ih (i:=i+1) (by omega) f
      exact ⟨y,j,t,fun s => .internal (b:=v.set "scale" i)
        (by simp [Point.cursor,step,dispatch,go,Point.set,Point.write]) rfl rfl
        ((h _).join (tail s)),rest⟩
    have stop := e.not.mpr (not_lt.mpr l)
    exact ⟨v,i,k+1,fun _ => .internal (by simp [Point.cursor,step,dispatch,stop])
      rfl rfl .refl,rem,st,Or.inr l⟩

end FixedPoint.Online.Proof.Rational
