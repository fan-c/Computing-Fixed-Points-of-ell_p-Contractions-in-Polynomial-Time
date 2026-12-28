import FixedPoint.Grid
import FixedPoint.Weights

/-! A complete failed round. Every inner law and the outer law are backed by
the actual EAH certificate interface. No boundary or reward inequality is input. -/
noncomputable section
open Finset
namespace FixedPoint
variable {J E A X B : Type} [Fintype J] [Nonempty J] [Fintype A] [Fintype E]
  [DecidableEq E] [Fintype X] [Fintype B]
  {P : Problem J} {a : Atoms J A} {w : J → Law A} {g : Grid P a w E}

abbrev FineGuess (J : Type) := J → {q : Block // q.feasible}

/-- One certified call of the inner game on the indicated cell box. -/
structure Trial (g : Grid P a w E) (X : Type) [Fintype X] where
  I : Cell J E
  fine : J → Tile
  lo : ∀ j, g.v j (I.lo j) = (fine j).c - (fine j).h
  hi : ∀ j, g.v j (I.hi j) = (fine j).c + (fine j).h
  small : ∀ j, (fine j).small g.B (P.p-1) P.ζ
  x : X → J → ℝ
  inside : ∀ k j, (fine j).fits (x k j)
  cube : ∀ k, InCube (x k)
  rejected : ∀ k, ¬P.accept (x k)
  μ : Law X
  coeff : J → E → ℝ
  coeff_eq : coeff = I.cert g.v μ x (fun k => P.G (x k))
  recovery : Recovered P.ζ μ (fun k (ψ : FineGuess J) =>
    ∑ j, I.par g.v (x k) (P.G (x k)) j * (ψ j).val.eval g.S ((fine j).z (x k j)))

namespace Trial
variable (t : Trial g X)

/-- The array is stored when the fine game returns. Later operations
read its entries without re-evaluating any map at the trial points. -/
def c := t.coeff

omit [Nonempty J] [Fintype E] in
theorem c_eq : t.c = t.I.cert g.v t.μ t.x (fun k => P.G (t.x k)) := t.coeff_eq
def win (j : J) (u : A) := (t.fine j).W g.B (a.u j u)

omit [Nonempty J] [Fintype E] in
theorem proper : t.I.Proper g.v := by
  intro j
  rw [t.lo, t.hi]
  linarith [(t.fine j).pos]

theorem mass (j : J) : ∑ e, |t.c j e| ≤ 1 := by
  rw [t.c_eq]
  exact t.I.cert_mass g.v t.μ t.x _ t.proper (fun k => P.G_bound (t.cube k)) j

theorem certified {s : J → ℝ} (hs : InCube s) (fix : P.F s = s)
    {y : J → A} (near : P.close s (a.point y)) (miss : ∀ j, ¬ t.win j (y j)) :
    7 * P.M ≤ pairing t.c (g.truth y) := by
  rw [t.c_eq]
  have hr := sub_pos.mpr P.hp
  let ψ : FineGuess J := fun j =>
    ⟨(t.fine j).block g.B (P.p-1) (a.u j (y j)) g.S,
      phi_feasible hr g.B_ok (t.fine j).pos
        (dist_one (a.cube j (y j)) (t.fine j).inCube) _⟩
  let Q := fun j v => (ψ j).val.eval g.S ((t.fine j).z v)
  apply t.I.boundary g.v t.μ t.x (fun k => P.G (t.x k))
    (fun j v => V (P.p-1) (a.u j (y j) - v)) Q
    t.proper (fun k => P.G_bound (t.cube k)) P.zeta_budget.le
    (fun k => P.rejected (t.cube k) hs fix (t.rejected k) near)
  · intro k j
    have h := Tile.pointwise hr g.B_ok (Params.degree_ok P.zeta_pos)
      (t.small j) (t.inside k j) (a.cube j (y j)) (t.cube k j)
    have hb : ¬(t.fine j).W g.B (a.u j (y j)) := miss j
    rw [flag_no hb, mul_zero, add_zero] at h
    exact h
  · exact t.recovery.bound P.zeta_pos.le ψ

end Trial

namespace Grid
omit [Fintype E] [Nonempty J] [DecidableEq E] in
theorem guesses_exist (g : Grid P a w E) (l : Hyp J) : Nonempty (g.Guess l) := by
  obtain ⟨u,_,hu⟩ := (w l.1).exists_le (fun u => flag (side (g.m l.1) (a.u l.1 u) ≠ l.2))
  have hle := hu.trans (g.median l.1 l.2)
  have h : side (g.m l.1) (a.u l.1 u) = l.2 := by
    by_contra hn
    rw [flag_yes hn] at hle
    norm_num at hle
  obtain ⟨q,_⟩ := g.actual_mem l (fun _ => u) h
  exact ⟨q⟩
end Grid

/-- The conditional laws use a common index type B, padded by repeats if needed.
q is the fine-window mass cap 1/N. -/
structure Round (g : Grid P a w E) (X B : Type) [Fintype X] [Fintype B] where
  boxes : Hyp J → B → Trial g X
  π : Law (Hyp J)
  μ : Hyp J → Law B
  q : ℝ
  fineMass : ∀ l b j, (w j).avg (fun u => flag ((boxes l b).win j u)) ≤ q
  fineBudget : Fintype.card J * (Fintype.card B * q) ≤ 1/8
  coarseBudget : g.β / g.K ≤ g.margin / 8
  recovery : Recovered P.ζ (joint π μ)
    (fun h (φ : ∀ l, g.Guess l) =>
      pairing (boxes h.1 h.2).c (g.read (φ h.1).val) +
      g.margin * D (boxes h.1 h.2).c g.α)

namespace Round
variable (r : Round g X B)

def good (l : Hyp J) := 0 < r.π.w l ∧ ∀ φ : g.Guess l,
    (r.μ l).avg (fun b => pairing (r.boxes l b).c (g.read φ.val) +
      g.margin * D (r.boxes l b).c g.α) ≤ 2*P.ζ

theorem has_good : ∃ l, r.good l := by
  letI : ∀ l, Nonempty (g.Guess l) := g.guesses_exist
  apply condition (P := g.Guess) r.π (fun l φ =>
    (r.μ l).avg (fun b => pairing (r.boxes l b).c (g.read φ.val) +
      g.margin * D (r.boxes l b).c g.α))
  intro φ
  have h := r.recovery.bound P.zeta_pos.le φ
  rw [joint_avg] at h
  exact h

def bad (l : Hyp J) := Z (g.opp l) (fun b => (r.boxes l b).win)
def R (l : Hyp J) :=
  rewards (r.μ l) (fun b => (r.boxes l b).c) g.α g.err (r.bad l) P.M g.margin

/-- There is no dependence of the algorithm's selected hypothesis on the hidden s. -/
theorem valid {l : Hyp J} (hl : r.good l) {s} (hs : InCube s) (fix : P.F s = s) :
    Valid w (fun y => P.close s (a.point y)) (r.R l) := by
  have hm : 0 ≤ g.margin := by
    have hd : 0 < (Fintype.card J:ℝ) := by exact_mod_cast Fintype.card_pos
    have := g.hT
    unfold Grid.margin
    positivity
  apply localize (r.μ l) w _ (fun b => (r.boxes l b).c) g.α g.truth
    (fun y => g.read (g.actual y)) g.err (r.bad l)
    P.M_pos P.zeta_pos.le P.zeta_budget hm g.α_nonneg
    (fun b => (r.boxes l b).mass) _ _ g.approx g.err_nonneg g.mean _ r.coarseBudget
  · intro y hy hz b
    exact (r.boxes l b).certified hs fix hy (fun j hw => hz j (Or.inr ⟨b,hw⟩))
  · intro y _ hz
    have h : side (g.m l.1) (a.u l.1 (y l.1)) = l.2 := by
      by_contra hh
      exact hz l.1 (Or.inl ⟨rfl,hh⟩)
    obtain ⟨φ, hφ⟩ := g.actual_mem l y h
    simpa only [hφ] using hl.2 φ
  · have h := union_cost w (g.opp l) (fun b => (r.boxes l b).win)
      (g.opposite_cost l) (r.fineMass l)
    exact h.trans (add_le_add le_rfl r.fineBudget)

end Round
end FixedPoint
