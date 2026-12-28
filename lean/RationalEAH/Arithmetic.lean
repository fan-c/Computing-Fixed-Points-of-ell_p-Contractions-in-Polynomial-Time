import RationalEAH.Cut

noncomputable section
namespace PolyOracle.Approx
open Finset


abbrev Wire := ℕ → ℚ
def Names (a : Wire) (x : ℝ) : Prop := ∀ d : ℕ, 0 < d → |(a d:ℝ)-x| ≤ 1/(d:ℝ)

def trim (d : ℕ) (q : ℚ) := (⌊(d:ℚ)*q⌋:ℚ)/d

theorem trim_bound {d : ℕ} (h : 0 < d) (q : ℚ) :
    |(trim d q:ℝ)-(q:ℝ)| ≤ 1/(d:ℝ) := by
  have p : (0:ℚ) < d := by exact_mod_cast h
  have g : |trim d q-q| ≤ (1:ℚ)/d := by
    rw [trim,abs_le]
    constructor
    · rw [neg_le_sub_iff_le_add,← sub_le_iff_le_add,sub_le_iff_le_add',← add_div,
        le_div_iff₀ p,mul_comm]
      linarith [Int.lt_floor_add_one ((d:ℚ)*q)]
    · have b : (⌊(d:ℚ)*q⌋:ℚ)/d ≤ q :=
        (div_le_iff₀ p).mpr (by rw [mul_comm];exact Int.floor_le _)
      exact (sub_nonpos.mpr b).trans (by positivity)
  have m := (Rat.cast_le (K:=ℝ)).mpr g
  push_cast at m
  exact m

def precision (d : ℕ) := 2^(d.log2+2)
def gate (a : Wire) : Wire := fun d => trim (precision d) (a (precision d))

variable {a b : Wire} {x y : ℝ}

theorem Names.gate (h : Names a x) : Names (gate a) x := by
  intro d p
  have k : 2*d ≤ precision d := by
    rw [precision,pow_succ]
    have := Nat.lt_log2_self (n:=d)
    omega
  have k' : 2*(d:ℝ) ≤ precision d := by exact_mod_cast k
  have l : 0 < precision d := by omega
  refine (abs_sub_le _ (a (precision d):ℝ) _).trans
    ((add_le_add (trim_bound l _) (h _ l)).trans ?_)
  rw [← add_div,show (1:ℝ)+1 = 2 by norm_num]
  exact (div_le_div_iff₀ (by positivity) (by positivity)).mpr (by linarith)

def lit (q : ℚ) : Wire := fun _ => q
theorem literal (q : ℚ) : Names (lit q) q := fun _ _ => by simp [lit]
theorem z : Names (lit 0) 0 := by simpa using literal 0
theorem o : Names (lit 1) 1 := by simpa using literal 1

def plus (a b : Wire) := gate fun d => a (2*d)+b (2*d)
def minus (a b : Wire) := gate fun d => a (2*d)-b (2*d)

theorem Names.plus (h : Names a x) (k : Names b y) : Names (plus a b) (x+y) := by
  apply Names.gate
  intro d p
  simp only [Rat.cast_add]
  rw [add_sub_add_comm]
  refine (abs_add_le _ _).trans ((add_le_add (h (2*d) (by omega)) (k _ (by omega))).trans_eq ?_)
  push_cast;ring

theorem Names.minus (h : Names a x) (k : Names b y) : Names (minus a b) (x-y) := by
  apply Names.gate
  intro d p
  simp only [Rat.cast_sub]
  rw [sub_sub_sub_comm]
  refine (abs_sub _ _).trans ((add_le_add (h (2*d) (by omega)) (k _ (by omega))).trans_eq ?_)
  push_cast;ring

def height (a : Wire) := ⌈|a 1|⌉₊ + 2
def times (a b : Wire) := gate fun d =>
  let u := d*(height a + height b)
  a u * b u

theorem Names.height_bound (h : Names a x) : |x|+1 ≤ (height a:ℝ) := by
  have u := h 1 (by decide)
  norm_num at u
  have v : |(a 1:ℝ)| ≤ (⌈|a 1|⌉₊:ℝ) := by exact_mod_cast Nat.le_ceil |a 1|
  rw [PolyOracle.Approx.height,Nat.cast_add,Nat.cast_ofNat]
  have r := abs_sub_le x (a 1:ℝ) 0
  rw [sub_zero,sub_zero,abs_sub_comm x] at r
  linarith

theorem Names.times (h : Names a x) (k : Names b y) : Names (times a b) (x*y) := by
  apply Names.gate
  intro d p
  let m := d*(height a+height b)
  have pos : 0 < m := by unfold m height;positivity
  have t : 1/(m:ℝ) ≤ 1 := (div_le_self zero_le_one (by exact_mod_cast pos : (1:ℝ) ≤ m))
  have b' : |(b m:ℝ)| ≤ height b := by
    have r := abs_sub_le (b m:ℝ) y 0
    simp only [sub_zero] at r
    linarith [k.height_bound,k m pos]
  have x' : |x| ≤ height a := by linarith [h.height_bound]
  change |((a m*b m:ℚ):ℝ)-x*y| ≤ _
  rw [Rat.cast_mul,show (a m:ℝ)*b m-x*y = (a m-x)*b m+x*(b m-y) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul]
  refine (add_le_add (mul_le_mul (h m pos) b' (abs_nonneg _) (by positivity))
    (mul_le_mul x' (k m pos) (abs_nonneg _) (by positivity))).trans_eq ?_
  have hh : 0 < (height a : ℝ)+height b := by unfold height;positivity
  unfold m
  push_cast
  field_simp
  ring

end PolyOracle.Approx
