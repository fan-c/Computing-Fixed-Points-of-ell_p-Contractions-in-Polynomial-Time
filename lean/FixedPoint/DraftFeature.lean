import FixedPoint.Approximation

/-! Local approximation from the ℓ_p draft, appendix "Partial sums".
The packed convention stores n differences and one last mass. -/
noncomputable section
open Finset
namespace FixedPoint.Draft
open Taylor

def mass (t : ℝ) (k : ℕ) := t^k-t^(k+1)

def read (t : ℝ) (n : ℕ) (x : ℕ → ℝ) :=
  (∑ k ∈ range n, mass t k*x k) + t^n*x n

theorem simplex {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) (n : ℕ) :
    (∀ k, 0 ≤ mass t k) ∧ 0 ≤ t^n ∧ (∑ k ∈ range n, mass t k) + t^n = 1 := by
  refine ⟨fun k => ?_,pow_nonneg ht.1 _,?_⟩
  · unfold mass
    rw [pow_succ]
    exact sub_nonneg.mpr (mul_le_of_le_one_right (pow_nonneg ht.1 _) ht.2)
  · induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ,mass]
      linarith

theorem partial_sums (t : ℝ) (n : ℕ) (s : ℕ → ℝ) :
    read t n (fun i => ∑ k ∈ range (i+1), s k) =
      ∑ k ∈ range (n+1), s k*t^k := by
  induction n with
  | zero => simp [read]
  | succ n ih =>
    unfold read at *
    dsimp only at *
    rw [sum_range_succ, sum_range_succ s (n+1),
      sum_range_succ (fun i => s i*t^i) (n+1),mass]
    linarith

def partialSum (a r δ : ℝ) (i : ℕ) := ∑ k ∈ range (i+1), a * b r δ k

theorem converts (a r δ t : ℝ) (n : ℕ) :
    read t n (partialSum a r δ) = (seriesBlock a r δ n).eval n t := by
  unfold partialSum
  rw [partial_sums,series_eval,P,mul_sum]
  simp only [mul_assoc]

theorem bounds {a r δ σ : ℝ} (ha : |a| ≤ 1) (hr : 0 < r)
    (hd : (r+1)*|δ| ≤ 1/4) (hs : σ*a = |a|) (i : ℕ) :
    |partialSum a r δ i| ≤ 2 ∧ |a|/2 ≤ σ*partialSum a r δ i := by
  have e : partialSum a r δ i = a*(1 + ∑ k ∈ range i, b r δ (k+1)) := by
    rw [partialSum,← mul_sum,sum_range_succ',b,add_comm _ (1:ℝ)]
  have m := (abs_sum_le_sum_abs (fun k => b r δ (k+1)) (range i)).trans (tail_mass hr hd i)
  obtain ⟨hl,hu⟩ := abs_le.mp m
  have p : 0 ≤ 1 + ∑ k ∈ range i, b r δ (k+1) := by linarith
  rw [e,abs_mul,abs_of_nonneg p,← mul_assoc,hs]
  constructor
  · nlinarith [mul_le_mul_of_nonneg_right ha p]
  · nlinarith [abs_nonneg a]

theorem inner_error {a r δ t : ℝ} (hr : 0 < r) (hd : (r+1)*|δ| ≤ 1/4)
    (ht : t ∈ Set.Icc (0:ℝ) 1) (ha : |a*(1+δ*t)| ≤ 1) (n : ℕ) :
    |V r (a*(1+δ*t)) - read t n (partialSum (V r a) r δ)| ≤ (1/2:ℝ)^n := by
  rw [converts]
  exact far_error hr hd (by rw [abs_of_nonneg ht.1];exact ht.2) ha n

def mix (t x y : ℝ) := (1-t)*x + t*y

theorem interpolate {t x y v ε : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1)
    (hx : |x-v| ≤ ε) (hy : |y-v| ≤ ε) : |mix t x y-v| ≤ ε := by
  rw [show mix t x y-v = (1-t)*(x-v)+t*(y-v) by unfold mix;ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,abs_of_nonneg ht.1,abs_of_nonneg (sub_nonneg.mpr ht.2)]
  exact (add_le_add (mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr ht.2))
    (mul_le_mul_of_nonneg_left hy ht.1)).trans_eq (by ring)

theorem zero {x y : ℝ} (hx : 0 < x) (hy : y ≤ 0) :
    x/(x-y) ∈ Set.Icc (0:ℝ) 1 ∧ mix (x/(x-y)) x y = 0 := by
  have p : 0 < x-y := by linarith
  refine ⟨⟨(div_pos hx p).le,(div_le_one p).mpr (by linarith)⟩,?_⟩
  unfold mix
  field_simp
  ring

/-- Search integer indices. The result stores both endpoint readings.
A sign change suffices. No monotonicity or separation bound is used. -/
structure Enclosure (f : ℕ → ℝ) (l u : ℕ) where
  i : ℕ
  left : l ≤ i
  right : i+1 ≤ u
  pos : 0 < f i
  neg : f (i+1) ≤ 0

def bisect (f : ℕ → ℝ) : (fuel l u : ℕ) → l < u → u ≤ l + 2^fuel →
    0 < f l → f u ≤ 0 → Enclosure f l u
  | 0,l,u,h,w,a,b => by
    have e : u = l+1 := by simp only [pow_zero] at w;omega
    exact ⟨l,le_rfl,e.ge,a,e ▸ b⟩
  | n+1,l,u,h,w,a,b => by
    rw [pow_succ] at w
    let m := l + 2^n
    by_cases z : m < u
    · by_cases good : 0 < f m
      · let r := bisect f n m u z (by unfold m;omega) good b
        exact ⟨r.i,(Nat.le_add_right _ _).trans r.left,r.right,r.pos,r.neg⟩
      · have hl : l < m := Nat.lt_add_of_pos_right (by positivity)
        let r := bisect f n l m hl le_rfl a (le_of_not_gt good)
        exact ⟨r.i,r.left,r.right.trans z.le,r.pos,r.neg⟩
    · exact bisect f n l u h (le_of_not_gt z) a b

theorem root (f : ℕ → ℝ) (n k : ℕ) (hk : 0 < k) (sz : k ≤ 2^n)
    (a : 0 < f 0) (b : f k ≤ 0) :
    let r := bisect f n 0 k hk (by simpa using sz) a b
    let t := f r.i/(f r.i-f (r.i+1))
    r.i < k ∧ t ∈ Set.Icc (0:ℝ) 1 ∧ mix t (f r.i) (f (r.i+1)) = 0 := by
  intro r t
  exact ⟨r.right,zero r.pos r.neg⟩

end FixedPoint.Draft
