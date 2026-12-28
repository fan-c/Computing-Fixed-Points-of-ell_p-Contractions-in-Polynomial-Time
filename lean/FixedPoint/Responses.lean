import FixedPoint.Round

/-! Deterministic bisection for Algorithm 5 and the order of quantifiers in
Algorithm 3. The chosen cell is independent of the returned certificate. -/
noncomputable section
open Finset
namespace FixedPoint

theorem pow_lip {x y : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) (k : ℕ) :
    |x^k-y^k| ≤ k * |x-y| := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show x^(k+1)-y^(k+1) = (x^k-y^k)*x + y^k*(x-y) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_pow y, Nat.cast_succ]
    linarith [mul_le_of_le_one_right (abs_nonneg (x^k-y^k)) hx,
      mul_le_of_le_one_left (abs_nonneg (x-y)) (pow_le_one₀ (abs_nonneg _) hy (n := k))]

theorem Block.lipschitz {q : Block} (hq : q.feasible) {x y : ℝ}
    (hx : |x| ≤ 1) (hy : |y| ≤ 1) (S : ℕ) :
    |q.eval S x - q.eval S y| ≤ (S:ℝ)*(S+1)*|x-y| := by
  induction S with
  | zero => simp [eval]
  | succ n ih =>
    have he : q.eval (n+1) x - q.eval (n+1) y =
        (q.eval n x - q.eval n y) + (q.plus n-q.minus n)*(x^(n+1)-y^(n+1)) := by
      unfold eval
      rw [sum_range_succ, sum_range_succ (n := n)]
      ring
    have hb : |q.plus n-q.minus n| ≤ 2 := by
      rw [abs_le]
      constructor <;> linarith [(abs_le.mp (hq.2.1 n)).1, (abs_le.mp (hq.2.1 n)).2,
        (abs_le.mp (hq.2.2 n)).1, (abs_le.mp (hq.2.2 n)).2]
    rw [he]
    apply (abs_add_le _ _).trans
    rw [abs_mul]
    apply (add_le_add ih (mul_le_mul hb (pow_lip hx hy (n+1)) (abs_nonneg _) (by norm_num))).trans
    push_cast
    exact le_of_eq (by ring)

def bisect (Q : ℝ → ℝ) (a b : ℝ) : ℕ → ℝ
  | 0 => (a+b)/2
  | n+1 =>
    let c := (a+b)/2
    if 0 ≤ Q c then bisect Q c b n else bisect Q a c n

theorem bisect_spec (Q : ℝ → ℝ) (L : ℝ)
    (lip : ∀ x y, |x| ≤ 1 → |y| ≤ 1 → |Q x-Q y| ≤ L*|x-y|)
    (n : ℕ) {a b : ℝ} (ha : -1 ≤ a) (hb : b ≤ 1) (hab : a ≤ b)
    (pa : 0 ≤ Q a) (pb : Q b ≤ 0) :
    bisect Q a b n ∈ Set.Icc a b ∧ |Q (bisect Q a b n)| ≤ L*(b-a)/2*(1/2:ℝ)^n := by
  induction n generalizing a b with
  | zero =>
    rw [bisect, pow_zero, mul_one]
    have hm : |(a+b)/2| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    have hl := lip ((a+b)/2) a hm (abs_le.mpr ⟨ha, hab.trans hb⟩)
    have hr := lip ((a+b)/2) b hm (abs_le.mpr ⟨ha.trans hab, hb⟩)
    rw [abs_of_nonneg (by linarith : 0 ≤ (a+b)/2-a)] at hl
    rw [abs_of_nonpos (by linarith : (a+b)/2-b ≤ 0)] at hr
    exact ⟨⟨by linarith, by linarith⟩,
      abs_le.mpr ⟨by linarith [(abs_le.mp hl).1], by linarith [(abs_le.mp hr).2]⟩⟩
  | succ n ih =>
    simp only [bisect]
    split
    · next h =>
      obtain ⟨hi,hv⟩ := ih (by linarith : -1 ≤ (a+b)/2) hb (by linarith) h pb
      exact ⟨⟨by linarith [hi.1],hi.2⟩, hv.trans_eq (by ring)⟩
    · next h =>
      obtain ⟨hi,hv⟩ := ih ha (by linarith : (a+b)/2 ≤ 1) (by linarith) pa (le_of_not_ge h)
      exact ⟨⟨hi.1,by linarith [hi.2]⟩, hv.trans_eq (by ring)⟩

theorem normalized_bisection {q : Block} (hq : q.feasible) (S n : ℕ) {δ : ℝ}
    (steps : (S:ℝ)*(S+1)*(1/2:ℝ)^n ≤ δ)
    (pl : 0 ≤ q.eval S (-1)) (pr : q.eval S 1 ≤ 0) :
    bisect (q.eval S) (-1) 1 n ∈ Set.Icc (-1:ℝ) 1 ∧
    |q.eval S (bisect (q.eval S) (-1) 1 n)| ≤ δ := by
  obtain ⟨h,h'⟩ := bisect_spec (q.eval S) ((S:ℝ)*(S+1))
    (fun _ _ hx hy => Block.lipschitz hq hx hy S) n le_rfl le_rfl (by norm_num) pl pr
  exact ⟨h, by linarith⟩

variable {J A E : Type} [Fintype J] [Nonempty J] [Fintype A] [Fintype E]
  [DecidableEq J] [DecidableEq E] {P : Problem J} {a : Atoms J A} {w : J → Law A}

/-- Consecutive positions in the ordered endpoint list on each axis.
Indices beyond the last endpoint are never used. -/
structure Axes (g : Grid P a w E) where
  n : J → ℕ
  atIndex : J → ℕ → E
  start : ∀ j, g.v j (atIndex j 0) = 0
  finish : ∀ j, g.v j (atIndex j (n j)) = 1
  inc : ∀ j k, k < n j → g.v j (atIndex j k) < g.v j (atIndex j (k+1))

def Axes.box {g : Grid P a w E} (ax : Axes g) (k : J → ℕ) : Cell J E :=
  ⟨fun j => ax.atIndex j (k j), fun j => ax.atIndex j (k j + 1)⟩

/-- One mixture, then one box, then any signed boundary response, then one hypothesis. -/
theorem choose_box (g : Grid P a w E) (ax : Axes g)
    (hc : (Fintype.card g.Active:ℝ) ≤ g.T) (q : ∀ l, g.Guess l) :
    ∃ k : J → ℕ, (∀ j, k j < ax.n j) ∧ (ax.box k).Proper g.v ∧
      ∀ c : J → E → ℝ,
      (∀ j, c j ((ax.box k).lo j) ≤ 0 ∧ 0 ≤ c j ((ax.box k).hi j) ∧
        ∀ e, e ≠ (ax.box k).lo j → e ≠ (ax.box k).hi j → c j e = 0) →
      (∀ j e, g.v j e = 0 ∨ g.v j e = 1 → c j e = 0) →
      ∃ l, pairing c (g.read (q l).val) + g.margin * D c g.α ≤ 0 := by
  obtain ⟨θ,hθ⟩ := g.mix hc q
  let bar := pool θ (fun l => g.read (q l).val)
  let pos := fun j e => g.v j e = 0 ∨ (g.v j e ≠ 1 ∧ 0 ≤ bar j e)
  have h : ∀ j, ∃ k < ax.n j, pos j (ax.atIndex j k) ∧ ¬pos j (ax.atIndex j (k+1)) := by
    intro j
    apply first_crossing (fun i => pos j (ax.atIndex j i)) (Or.inl (ax.start j))
    simp [pos, ax.finish j]
  choose k hk cross using h
  refine ⟨k, hk, fun j => ax.inc j _ (hk j), fun c signs zero => ?_⟩
  apply outer_response θ _ c _ _ _ hθ
  apply inward_of_signs (ax.box k) _ _ signs
  · intro j nz
    exact ((cross j).1.resolve_left (fun h => nz (zero j _ (Or.inl h)))).2
  · intro j nz
    by_contra! hq
    have hn : g.v j ((ax.box k).hi j) ≠ 1 := fun h => nz (zero j _ (Or.inr h))
    exact (cross j).2 (Or.inr ⟨hn,hq.le⟩)

end FixedPoint
