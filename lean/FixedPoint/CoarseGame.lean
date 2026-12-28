import FixedPoint.HopeBox
import FixedPoint.FineGame
import FixedPoint.Conditioning

/-! Assembly of both games on the partitions for one round. All returned
boxes use the same padding length for the inner call. -/
noncomputable section
open Finset
namespace FixedPoint
open Features EAH

variable {J A E C : Type} [Fintype J] [Nonempty J] [DecidableEq J] [Fintype A]
  [Fintype E] [DecidableEq E] [Fintype C] [DecidableEq C]
  {P : Problem J} {a : Atoms J A} {w : J → Law A} {g : Grid P a w E}

/-- Input from the two partitions. A tag is a coarse interval index. -/
structure Frame (g : Grid P a w E) (C : Type) [Fintype C] where
  labels : Labels g C
  ax : Axes g
  cell : ∀ k : J → ℕ, (∀ j, k j < ax.n j) → Region g
  box : ∀ k hk, (cell k hk).I = ax.box k
  active : (Fintype.card g.Active:ℝ) ≤ g.T
  cap : ℝ
  pos : 0 ≤ cap
  light : ∀ k hk j, (w j).avg (fun u => flag (((cell k hk).fine j).W g.B (a.u j u))) ≤ cap
  fineBudget : (Fintype.card J:ℝ) * ((Fintype.card (CoarseKeys J C g.S) + 1:ℝ)*cap) ≤ 1/8
  coarseBudget : g.β / g.K ≤ g.margin / 8

namespace Frame
variable (f : Frame g C) (n : ℕ) (K : Kit (FineKeys J g.S) P.ζ)

abbrev LightTrial (f : Frame g C) (K : Kit (FineKeys J g.S) P.ζ) :=
  {t : Trial g (Fin K.N) // (∀ j, (w j).avg (fun u => flag (t.win j u)) ≤ f.cap) ∧
    ∃ k hk, t.I = (f.cell k hk).I ∧ t.fine = (f.cell k hk).fine}

abbrev Move (f : Frame g C) (K : Kit (FineKeys J g.S) P.ζ) := Hyp J × f.LightTrial K

def normal (g : Grid P a w E) (j : J) (e : E) := (g.C j e).z (g.v j e)

def rows : Rows (CoarseKeys J C g.S) (f.Move K) where
  c m := g.margin * D m.2.val.c g.α
  g m := gradient f.labels.tag m.2.val.c (normal g) m.1
  bounded m i := gradient_bound f.labels.tag _ _ (fun j e => Tile.z_bound (g.fit j e))
    m.2.val.mass m.1 i

def payoff (m : f.Move K) (q : ∀ l, g.Guess l) :=
  pairing m.2.val.c (g.read (q m.1).val) + g.margin * D m.2.val.c g.α

theorem rows_blocks (m : f.Move K) (q : ∀ l, g.Guess l)
    (b : Hyp J → J → C → Block)
    (h : ∀ l j e, b l j (f.labels.tag j e) = (q l).val j e) :
    (f.rows K).u m (fun i => coeff (b i.1 i.2.1 i.2.2.1) i.2.2.2) = f.payoff K m q := by
  rw [Rows.u]
  simp only [rows,gradient_eq,h,normal,payoff]
  exact add_comm _ _

theorem rows_flat (m : f.Move K) (q : ∀ l, g.Guess l) :
    (f.rows K).u m (f.labels.flat q) = f.payoff K m q :=
  f.rows_blocks K m q (f.labels.blocks q)
    (fun l j e => (q l).property.2.1 _ _ _ (f.labels.cover j e))

def found := ∃ k hk, (f.cell k hk).found n

theorem respond (steps : Region.Enough g n) (x : CoarseKeys J C g.S → ℝ)
    (hx : f.labels.box.inside x) :
    f.found n ∨ ∃ m, (f.rows K).u m x ≤ P.ζ := by
  obtain ⟨q,hq⟩ := f.labels.lift x hx
  obtain ⟨k,hk,_,h⟩ := choose_box g f.ax f.active q
  obtain he | ⟨t,hI,hf⟩ := (f.cell k hk).run n steps K
  · exact Or.inl ⟨k,hk,he⟩
  right
  rw [← f.box k hk,← hI] at h
  obtain ⟨l,hl⟩ := h t.c (by rw [t.c_eq]; exact t.I.cert_sign g.v t.μ t.x _ t.proper)
    (by rw [t.c_eq];exact t.I.cert_cube g.v t.μ t.x (fun i => P.F (t.x i)) (fun i => P.maps (t.cube i)) g.ends t.proper)
  have ht : ∀ j, (w j).avg (fun u => flag (t.win j u)) ≤ f.cap := by
    intro j
    unfold Trial.win
    rw [hf]
    exact f.light k hk j
  let m : f.Move K := (l,⟨t,ht,k,hk,hI,hf⟩)
  let b := fun (l : Hyp J) (j : J) (c : C) => decode (S := g.S) (fun k => x (l,j,c,k))
  have he := f.rows_blocks K m q b (fun l j e => (hq l j e).symm)
  simp only [b,decode_eq] at he
  exact ⟨m,he.le.trans (hl.trans P.zeta_pos.le)⟩

theorem run_stored (steps : Region.Enough g n) (L : Kit (CoarseKeys J C g.S) P.ζ) :
    f.found n ∨ ∃ (B : Type) (_ : Fintype B) (R : Round g (Fin K.N) B),
      Fintype.card B ≤ Fintype.card (CoarseKeys J C g.S) + 1 ∧
      ∀ l i, ∃ k hk, (R.boxes l i).I = (f.cell k hk).I ∧
        (R.boxes l i).fine = (f.cell k hk).fine := by
  obtain he | ⟨ms,μ,sparse,hr⟩ := solve L f.labels.valid f.labels.bounded (f.respond n K steps)
  · exact Or.inl he
  right
  let l := fun i : μ.Support => (ms i.val).1
  let T := fun (_ : Hyp J) (i : μ.Support) => (ms i.val).2.val
  have hc : (Fintype.card μ.Support:ℝ) ≤ Fintype.card (CoarseKeys J C g.S) + (1:ℝ) := by
    exact_mod_cast sparse
  refine ⟨μ.Support,inferInstance,⟨T,μ.onSupport.marginal l,μ.onSupport.given l,f.cap,
    fun _ i => (ms i.val).2.property.1,?_,f.coarseBudget,?_⟩,sparse,
      fun _ i => (ms i.val).2.property.2⟩
  · exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hc f.pos)
      (Nat.cast_nonneg _)).trans f.fineBudget
  · refine (μ.restrict hr).map (fun i => (l i,i)) (μ.onSupport.factor l) ?_
    intro q
    exact ⟨⟨f.labels.flat q,f.labels.encode q⟩,fun i _ => f.rows_flat K (ms i.val) q⟩

theorem run (steps : Region.Enough g n) (L : Kit (CoarseKeys J C g.S) P.ζ) :
    f.found n ∨ ∃ (B : Type) (_ : Fintype B), Nonempty (Round g (Fin K.N) B) := by
  rcases f.run_stored n K steps L with e|⟨B,h,R,_,_⟩
  · exact Or.inl e
  · exact Or.inr ⟨B,h,⟨R⟩⟩

end Frame
end FixedPoint
