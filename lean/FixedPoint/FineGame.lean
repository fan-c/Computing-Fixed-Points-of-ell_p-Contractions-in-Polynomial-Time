import FixedPoint.Features
import FixedPoint.Engine
import FixedPoint.Responses

/-! The actual inner EAH call. Each move is produced from a coefficient guess
by endpoint tests and a fixed number of normalized bisection steps. -/
noncomputable section
open Finset
namespace FixedPoint
open Features EAH

def pick (q : Block) (S n : ℕ) : ℝ :=
  if q.eval S (-1) ≤ 0 then -1
  else if 0 ≤ q.eval S 1 then 1 else bisect (q.eval S) (-1) 1 n

theorem pick_spec {q : Block} (hq : q.feasible) (S n : ℕ) {δ : ℝ}
    (steps : (S:ℝ)*(S+1)*(1/2:ℝ)^n ≤ δ) :
    |pick q S n| ≤ 1 ∧ ((pick q S n = -1 ∧ q.eval S (pick q S n) ≤ 0) ∨
      (pick q S n = 1 ∧ 0 ≤ q.eval S (pick q S n)) ∨ |q.eval S (pick q S n)| ≤ δ) := by
  unfold pick
  split
  · next h => simp [h]
  · next h =>
    split
    · next h' => simp [h']
    · next h' =>
      obtain ⟨hh,he⟩ := normalized_bisection hq S n steps (le_of_not_ge h) (le_of_not_ge h')
      exact ⟨abs_le.mpr hh,Or.inr (Or.inr he)⟩

variable {J E A : Type} [Fintype J] [Nonempty J] [Fintype E] [DecidableEq E] [Fintype A]
  {P : Problem J} {a : Atoms J A} {w : J → Law A} {g : Grid P a w E}

abbrev FineKeys (J : Type) (S : ℕ) := J × Key S

structure Region (g : Grid P a w E) where
  I : Cell J E
  fine : J → Tile
  lo : ∀ j, g.v j (I.lo j) = (fine j).c - (fine j).h
  hi : ∀ j, g.v j (I.hi j) = (fine j).c + (fine j).h
  small : ∀ j, (fine j).small g.B (P.p-1) P.ζ

namespace Region

variable (d : Region g) (n : ℕ)

def query (q : FineGuess J) (j : J) :=
  (d.fine j).c + (d.fine j).h * pick (q j).val g.S n

omit [Nonempty J] [Fintype E] [DecidableEq E] in
theorem proper : d.I.Proper g.v := by
  intro j
  rw [d.lo,d.hi]
  linarith [(d.fine j).pos]

def Enough (g : Grid P a w E) (n : ℕ) : Prop :=
  (g.S:ℝ)*(g.S+1)*(1/2:ℝ)^n ≤ P.ζ / Fintype.card J

omit [Nonempty J] [Fintype E] [DecidableEq E] in
theorem normalized (q : FineGuess J) (j : J) :
    (d.fine j).z (d.query n q j) = pick (q j).val g.S n := by
  rw [query,Tile.z, add_sub_cancel_left, mul_div_cancel_left₀ _ (d.fine j).pos.ne']

omit [Nonempty J] [Fintype E] [DecidableEq E] in
theorem inside (steps : Enough g n) (q : FineGuess J) (j : J) :
    (d.fine j).fits (d.query n q j) := by
  rw [Tile.fits, query, add_sub_cancel_left, abs_mul, abs_of_pos (d.fine j).pos]
  exact mul_le_of_le_one_right (d.fine j).pos.le (pick_spec (q j).property g.S n steps).1

omit [Nonempty J] [Fintype E] [DecidableEq E] in
theorem cube (steps : Enough g n) (q : FineGuess J) : InCube (d.query n q) := by
  intro j
  obtain ⟨hl,hr⟩ := abs_le.mp (d.inside n steps q j)
  have ha := (g.ends j (d.I.lo j)).1
  have hb := (g.ends j (d.I.hi j)).2
  rw [d.lo] at ha
  rw [d.hi] at hb
  constructor <;> linarith

def payoff (x : J → ℝ) (q : FineGuess J) :=
  ∑ j, d.I.par g.v x (P.G x) j * (q j).val.eval g.S ((d.fine j).z (x j))

omit [Fintype E] [DecidableEq E] in
theorem ger (steps : Enough g n) (q : FineGuess J) :
    d.payoff (d.query n q) q ≤ P.ζ := by
  have hd : 0 < (Fintype.card J:ℝ) := by exact_mod_cast Fintype.card_pos
  apply le_trans _ (mul_div_cancel₀ P.ζ hd.ne').le
  apply d.I.response g.v d.proper (P.G_bound (d.cube n steps q)) (div_nonneg P.zeta_pos.le hd.le)
  intro j
  dsimp only
  rw [d.normalized,d.lo,d.hi,query]
  rcases (pick_spec (q j).property g.S n steps).2 with ⟨h,hq⟩|⟨h,hq⟩|h
  · exact Or.inl ⟨by rw [h];ring,hq⟩
  · exact Or.inr (Or.inl ⟨by rw [h];ring,hq⟩)
  · exact Or.inr (Or.inr h)

abbrev Rejection := {q : FineGuess J // ¬ P.accept (d.query n q)}
def X (m : d.Rejection n) := d.query n m.val

def rows (steps : Enough g n) : Rows (FineKeys J g.S) (d.Rejection n) where
  c _ := 0
  g m i := d.I.par g.v (d.X n m) (P.G (d.X n m)) i.1 *
    ψ ((d.fine i.1).z (d.X n m i.1)) i.2
  bounded m i := by
    obtain ⟨hl,hr⟩ := Features.bounds (Tile.z_bound (d.inside n steps m.val i.1)) i.2
    have hg := (split_bounds (x := d.X n m i.1) (d.proper i.1) (P.G_bound (d.cube n steps m.val) i.1)).2.2.2
    rw [X,abs_mul,abs_of_nonneg hl]
    exact (mul_le_of_le_one_left hl hg).trans hr

def flat (g : Grid P a w E) (q : FineGuess J) (i : FineKeys J g.S) :=
  coeff (q i.1).val i.2

omit [Fintype E] [DecidableEq E] in
theorem rows_eq (steps : Enough g n) (m : d.Rejection n) (q : FineGuess J) :
    (d.rows n steps).u m (flat g q) = d.payoff (d.X n m) q := by
  rw [Rows.u,Fintype.sum_prod_type]
  simp only [rows,flat,zero_add,mul_assoc,← mul_sum,Features.eval,payoff]

def found := ∃ q, P.accept (d.query n q)

omit [Fintype E] in
theorem run (steps : Enough g n) (K : Kit (FineKeys J g.S) P.ζ) :
    d.found n ∨ ∃ t : Trial g (Fin K.N), t.I = d.I ∧ t.fine = d.fine := by
  let B : Box (FineKeys J g.S) := ⟨fun _ => -1, fun _ => 1⟩
  have respond : ∀ x, B.inside x → d.found n ∨ ∃ m, (d.rows n steps).u m x ≤ P.ζ := by
    intro x hx
    let q : FineGuess J := fun j => ⟨decode (S := g.S) (fun i => x (j,i)),
      decode_feasible _ (fun i => abs_le.mpr (hx (j,i)))⟩
    by_cases h : P.accept (d.query n q)
    · exact Or.inl ⟨q,h⟩
    right
    have he : flat g q = x := by
      funext i
      exact decode_eq (fun k => x (i.1,k)) i.2
    refine ⟨⟨q,h⟩,?_⟩
    rw [← he,d.rows_eq]
    exact d.ger n steps q
  obtain h | ⟨ms,μ,_,hr⟩ := solve K (by intro i; norm_num [B]) (by intro i; norm_num [B]) respond
  · exact Or.inl h
  right
  refine ⟨⟨d.I,d.fine,d.lo,d.hi,d.small, fun i => d.X n (ms i),
    fun i => d.inside n steps (ms i).val, fun i => d.cube n steps (ms i).val,
    fun i => (ms i).property,μ,d.I.cert g.v μ (fun i => d.X n (ms i))
      (fun i => P.G (d.X n (ms i))),rfl,?_⟩,rfl,rfl⟩
  refine hr.map id (fun _ => rfl) (fun q =>
    ⟨⟨flat g q,fun i => abs_le.mp (coeff_box (q i.1).property i.2)⟩,fun i _ => ?_⟩)
  exact d.rows_eq n steps (ms i) q

end Region
end FixedPoint
