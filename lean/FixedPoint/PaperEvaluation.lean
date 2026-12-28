import FixedPoint.PaperPrecision

noncomputable section
open Finset Real
namespace FixedPoint.One.Paper

namespace Grid
def round (b : ℕ) (t : ℝ) :=
  let u := (2:ℝ)^b*t
  let k := (⌊u⌋₊:ℝ)
  (if k+1/2 < u then k+1 else k)/(2:ℝ)^b

theorem spec (b : ℕ) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    round b t ∈ Set.Icc (0:ℝ) 1 ∧ |round b t-t| ≤ (1/2:ℝ)^b/2 ∧
    ∃ i : ℕ, round b t = i/(2:ℝ)^b := by
  let u := (2:ℝ)^b*t
  let k := ⌊u⌋₊
  have l : (k:ℝ) ≤ u := Nat.floor_le (mul_nonneg (by positivity) ht.1)
  have r : u < (k:ℝ)+1 := Nat.lt_floor_add_one u
  have f : u ≤ (2:ℝ)^b := mul_le_of_le_one_right (by positivity) ht.2
  have g : 0 < (2:ℝ)^b := by positivity
  have d (i : ℕ) (hi : (i:ℝ) ≤ 2^b) (hl : (i:ℝ)-1/2 ≤ u) (hr : u ≤ (i:ℝ)+1/2) :
      (i:ℝ)/2^b ∈ Set.Icc (0:ℝ) 1 ∧ |(i:ℝ)/2^b-t| ≤ (1/2:ℝ)^b/2 ∧
      ∃ j : ℕ, (i:ℝ)/2^b = j/2^b := by
    refine ⟨⟨by positivity,(div_le_one g).mpr hi⟩,?_,i,rfl⟩
    rw [abs_le,div_pow,one_pow]
    unfold u at hl hr
    constructor <;> field_simp <;> linarith
  change (if (k:ℝ)+1/2 < u then (k:ℝ)+1 else k)/2^b ∈ _ ∧ _
  unfold round
  dsimp only
  split
  · rename_i h
    have q : k < 2^b := by exact_mod_cast (show (k:ℝ) < 2^b by linarith)
    have hi : ((k+1:ℕ):ℝ) ≤ 2^b := by exact_mod_cast q
    have he := d (k+1) hi (by push_cast;linarith) (by push_cast;linarith)
    push_cast at he
    simpa only [if_pos h,k,u] using he
  · rename_i h
    simpa only [if_neg h,k,u] using d k (l.trans f) (by linarith) (by linarith)

end Grid

variable {J : Type} [Fintype J] [Nonempty J] (P : Input J)

structure Device (P : Input J) where
  O : (J → ℝ) → J → ℝ
  cube : ∀ x, InCube x → InCube (O x)
  err : ∀ x, InCube x → dist₁ (O x) (P.F x) ≤ 2*((plan P).d*(plan P).Δ)

def Device.feed {P : Input J} (a : Device P) : Feed P where
  Y x j := (1-γ P)*a.O x j
  e := (plan P).d*(plan P).Δ
  safe := (plan P).sufficient_bits
  cube x hx j := ⟨mul_nonneg (by linarith [(gamma P).2.1]) (a.cube x hx j).1,
    mul_le_one₀ (by linarith [(gamma P).1]) (a.cube x hx j).1 (a.cube x hx j).2⟩
  close x hx := by
    apply le_trans _ (a.err x hx)
    apply sum_le_sum
    intro j _
    change |(1-γ P)*a.O x j - (1-γ P)*P.F x j| ≤ _
    rw [← mul_sub,abs_mul,abs_of_nonneg (by linarith [(gamma P).2.1] : 0 ≤ 1-γ P)]
    exact mul_le_of_le_one_left (abs_nonneg _) (by linarith [(gamma P).1])

def snap (b : ℕ) (x : J → ℝ) (j : J) := Grid.round b (x j)

omit [Fintype J] [Nonempty J] in
theorem snap_cube {x : J → ℝ} (hx : InCube x) (b : ℕ) : InCube (snap b x) :=
  fun j => (Grid.spec b (hx j)).1

omit [Nonempty J] in
theorem snap_close {x : J → ℝ} (hx : InCube x) (b : ℕ) :
    dist₁ (snap b x) x ≤ Fintype.card J * (1/2:ℝ)^b :=
  (sum_le_sum (s := univ) (fun j _ => (Grid.spec b (hx j)).2.1.trans
    (show (1/2:ℝ)^b/2 ≤ (1/2:ℝ)^b by linarith [show (0:ℝ) ≤ (1/2:ℝ)^b by positivity]))).trans_eq
    (by simp)

def device (gridInput : Bool) : Device P := by
  let b := (plan P).bits
  let copy (x : J → ℝ) := if gridInput then snap b x else x
  have h (x) (hx : InCube x) : InCube (copy x) := by
    unfold copy;split;exact snap_cube hx _;exact hx
  refine ⟨fun x => snap b (P.F (copy x)),fun x hx => snap_cube (P.cube _ (h x hx)) _,?_⟩
  intro x hx
  have e : dist₁ (copy x) x ≤ Fintype.card J * (1/2:ℝ)^b := by
    unfold copy;split
    · exact snap_close hx b
    · simp [dist₁]
  apply (triangle _ (P.F (copy x)) _).trans
  change _ ≤ 2*((Fintype.card J:ℝ)*(1/2:ℝ)^b)
  linarith [snap_close (P.cube _ (h x hx)) b,(P.lip _ _ (h x hx) hx).trans e]

end FixedPoint.One.Paper
