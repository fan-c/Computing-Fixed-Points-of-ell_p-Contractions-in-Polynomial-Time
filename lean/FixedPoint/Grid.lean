import FixedPoint.Tiles
import FixedPoint.Bang
import FixedPoint.Recovery

/-! The coarse game. A guess uses one coefficient block per coarse tile.
E can be padded on shorter axes. Artificial cube endpoints may use dummy
terminal blocks since their signed coefficients vanish. -/
noncomputable section
open Finset
namespace FixedPoint

abbrev Hyp (J : Type) := J × Bool

structure Atoms (J A : Type) where
  u : J → A → ℝ
  cube : ∀ j a, u j a ∈ Set.Icc (0:ℝ) 1

def Atoms.point {J A : Type} (a : Atoms J A) (y : J → A) := fun j => a.u j (y j)

variable {J A E : Type} [Fintype J] [Nonempty J] [Fintype A] [Fintype E]
  {P : Problem J} {a : Atoms J A} {w : J → Law A}

structure Grid (P : Problem J) (a : Atoms J A) (w : J → Law A) (E : Type) where
  B : ℝ
  K : ℝ
  T : ℝ
  hB : 4*P.p ≤ B
  hK : B ≤ K
  hT : 0 < T
  v : J → E → ℝ
  ends : ∀ j e, v j e ∈ Set.Icc (0:ℝ) 1
  C : J → E → Tile
  fit : ∀ j e, (C j e).fits (v j e)
  m : J → ℝ
  median : ∀ j b, (w j).avg (fun u => flag (side (m j) (a.u j u) ≠ b)) ≤ 1/2
  dist : ∀ j e, (C j e).wellSpaced K (m j)
  small : ∀ j e, (C j e).small B (P.p-1) P.ζ
  light : ∀ j e, (w j).avg (fun u => flag ((C j e).W B (a.u j u))) ≤ 1/K

namespace Grid
variable (g : Grid P a w E)

omit [Nonempty J] [Fintype E] in
theorem B_ok : 4*(P.p-1+1) ≤ g.B := by simpa using g.hB
omit [Nonempty J] [Fintype E] in
theorem B_pos : 0 < g.B := by linarith [g.hB,P.hp]
omit [Nonempty J] [Fintype E] in
theorem K_pos : 0 < g.K := g.B_pos.trans_le g.hK

def S (_ : Grid P a w E) := Params.degree P.ζ
def β := 2*(g.B/g.K)^(P.p-1)
def margin := 1/(12*(Fintype.card J:ℝ)*g.T)
def α (j : J) (e : E) := (g.C j e).scale (g.m j) (P.p-1)
def err (j : J) (e : E) (u : A) :=
  g.β * g.α j e * flag ((g.C j e).W g.B (a.u j u))
def opp (l : Hyp J) (j : J) (u : A) := j = l.1 ∧ side (g.m j) (a.u j u) ≠ l.2
def truth (y : J → A) (j : J) (e : E) := V (P.p-1) (a.u j (y j) - g.v j e)
def read (q : J → E → Block) (j : J) (e : E) := (q j e).eval g.S ((g.C j e).z (g.v j e))
def actual (y : J → A) (j : J) (e : E) := (g.C j e).block g.B (P.p-1) (a.u j (y j)) g.S

/-- The permitted coefficient guesses for the specified median hypothesis. -/
def Guess (l : Hyp J) := {q : J → E → Block //
    (∀ j e, (q j e).feasible) ∧
    (∀ j e e', g.C j e = g.C j e' → q j e = q j e') ∧
    ∀ e, ¬(g.C l.1 e).last → l.2 ≠ side (g.m l.1) (g.C l.1 e).c →
      (q l.1 e).forced (sgnSide l.2) (g.α l.1 e)}

omit [Nonempty J] [Fintype E] in
theorem actual_mem (l : Hyp J) (y : J → A)
    (hy : side (g.m l.1) (a.u l.1 (y l.1)) = l.2) :
    ∃ q : g.Guess l, q.val = g.actual y := by
  have hr := sub_pos.mpr P.hp
  refine ⟨⟨g.actual y, ?_, ?_, ?_⟩, rfl⟩
  · intro j e
    exact phi_feasible hr g.B_ok (g.C j e).pos (dist_one (a.cube _ _) (g.C j e).inCube) _
  · intro j e e' he
    simp only [actual, he]
  · intro e hn hs
    rw [← hy] at hs ⊢
    exact Tile.median hr g.B_ok g.hK (g.dist l.1 e) hn hs g.S

omit [Nonempty J] [Fintype E] in
theorem α_nonneg (j : J) (e : E) : 0 ≤ g.α j e :=
  Tile.scale_nonneg g.K_pos (g.dist j e) _

omit [Nonempty J] [Fintype E] in
theorem β_pos : 0 < g.β := by
  have := g.K_pos
  have := g.B_pos
  unfold β
  positivity

omit [Nonempty J] [Fintype E] in
theorem err_nonneg (j : J) (e : E) (u : A) : 0 ≤ g.err j e u :=
  mul_nonneg (mul_nonneg g.β_pos.le (g.α_nonneg j e)) (flag_nonneg _)

omit [Nonempty J] [Fintype E] in
theorem mean (j : J) (e : E) :
    (w j).avg (g.err j e) ≤ g.β / g.K * g.α j e := by
  unfold err
  rw [Law.scale]
  apply le_trans (mul_le_mul_of_nonneg_left (g.light j e)
    (mul_nonneg g.β_pos.le (g.α_nonneg j e)))
  exact le_of_eq (by ring)

omit [Fintype E] in
theorem approx (y : J → A) (j : J) (e : E) :
    |g.truth y j e - g.read (g.actual y) j e| ≤ P.ζ + g.err j e (y j) := by
  have hr := sub_pos.mpr P.hp
  exact (Tile.pointwise hr g.B_ok (Params.degree_ok P.zeta_pos) (g.small j e)
    (g.fit j e) (a.cube j (y j)) (g.ends j e)).trans
      (add_le_add le_rfl (Tile.coarse g.B_pos g.K_pos hr (g.dist j e)))

omit [Fintype E] [Nonempty J] in
theorem opposite_cost (l : Hyp J) :
    ∑ j, (w j).avg (fun u => flag (g.opp l j u)) ≤ 1/2 := by
  classical
  rw [sum_eq_single l.1]
  · simpa [opp] using g.median l.1 l.2
  · intro j _ hne
    simp [opp, hne, flag]
  · simp

omit [Fintype E] [Nonempty J] in
theorem large (q : ∀ l, g.Guess l) (j : J) (e : E) (ha : 0 < g.α j e) :
    ∃ l, g.α j e ≤ |g.read (q l).val j e| := by
  let l : Hyp J := (j, !(side (g.m j) (g.C j e).c))
  have hn : ¬(g.C j e).last := by
    intro h
    simp [α, Tile.scale, h] at ha
  have hf := (q l).property.2.2 e hn (by simp [l])
  exact ⟨l, Block.lower (by unfold sgnSide; split <;> norm_num)
    hf (Tile.z_bound (g.fit j e)) g.S⟩

abbrev Active := {i : J × E // 0 < g.α i.1 i.2}

/-- The margin uses exactly 2d hypotheses and only positive-scale endpoints. -/
theorem mix [DecidableEq J] [DecidableEq E]
    (hc : (Fintype.card g.Active:ℝ) ≤ g.T) (q : ∀ l, g.Guess l) :
    ∃ θ : Law (Hyp J), ∀ j e, g.margin * g.α j e ≤
      |pool θ (fun l => g.read (q l).val) j e| := by
  let ξ := fun i : g.Active => fun l : Hyp J => g.read (q l).val i.val.1 i.val.2
  obtain ⟨θ,hθ⟩ := Bang.mixture g.hT hc ξ (fun i => g.α i.val.1 i.val.2)
    (fun i => g.large q _ _ i.property)
  refine ⟨θ, fun j e => ?_⟩
  by_cases h : 0 < g.α j e
  · have hc' : (6:ℝ) * Fintype.card (Hyp J) * g.T = 12 * Fintype.card J * g.T := by
      rw [Fintype.card_prod, Fintype.card_bool, Nat.cast_mul, Nat.cast_ofNat]; ring
    have hn := hθ ⟨(j,e),h⟩
    rw [hc'] at hn
    exact hn
  · have hz := le_antisymm (le_of_not_gt h) (g.α_nonneg j e)
    rw [hz,mul_zero]
    exact abs_nonneg _

end Grid
end FixedPoint
