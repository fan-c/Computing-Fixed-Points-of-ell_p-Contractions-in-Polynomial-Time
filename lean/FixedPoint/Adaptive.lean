import FixedPoint.Refinement
import FixedPoint.Selection

/-! A changing subdivision of the step weights. We track the mass of whole
subintervals in the comparator neighborhood. Splitting may only increase it.
The splitting rule and its data do not take the comparator as an argument. -/
noncomputable section
open Finset Real
namespace FixedPoint
open EAH

variable {J : Type} [Fintype J] [Nonempty J] [DecidableEq J] {P : Problem J}

/-- Intervals of zero length are harmless padding for shorter axes. -/
structure State (J : Type) where
  N : ℕ
  m : J → Mesh N
  w : J → Law (Fin N)
  zero : ∀ j i, (m j).cut i.val = (m j).cut (i.val+1) → (w j).w i = 0

namespace State
variable (b : State J)
def lo (j : J) (i : Fin b.N) := (b.m j).cut i.val
def hi (j : J) (i : Fin b.N) := (b.m j).cut (i.val+1)
def inner (s : J → ℝ) (ρ : ℝ) (j : J) (i : Fin b.N) :=
  s j - ρ ≤ b.lo j i ∧ b.hi j i ≤ s j + ρ
def whole (s : J → ℝ) (ρ : ℝ) (y : J → Fin b.N) := ∀ j, b.inner s ρ j (y j)
def potential (s : J → ℝ) (ρ : ℝ) := mass b.w (b.whole s ρ)

end State

/-- One subdivision. Sum the masses of the new pieces of each old interval. -/
structure Subdivision (b t : State J) where
  up : J → Fin t.N → Fin b.N
  left : ∀ j i, b.lo j (up j i) ≤ t.lo j i
  right : ∀ j i, t.hi j i ≤ b.hi j (up j i)
  equal : ∀ j f, (b.w j).avg f = (t.w j).avg (fun i => f (up j i))

omit [Nonempty J] in
theorem product_mass {A : Type} [Fintype A] (w : J → Law A) (near : J → A → Prop) :
    mass w (fun y => ∀ j, near j (y j)) =
      ∏ j, (w j).avg (fun i => flag (near j i)) := by
  classical
  unfold Law.avg mass
  rw [Fintype.prod_sum]
  apply sum_congr rfl
  intro y _
  rw [prod_mul_distrib]
  symm
  rw [mul_comm]
  by_cases h : ∀ j, near j (y j)
  · simp [flag_yes h, fun j => flag_yes (h j)]
  · rw [flag_no h]
    push_neg at h
    obtain ⟨j,hj⟩ := h
    rw [prod_eq_zero (mem_univ j) (flag_no hj)]

omit [Nonempty J] in
theorem Subdivision.potential {b t : State J} (r : Subdivision b t) (s : J → ℝ) (ρ : ℝ) :
    b.potential s ρ ≤ t.potential s ρ := by
  unfold State.potential State.whole
  rw [product_mass,product_mass]
  apply prod_le_prod (fun j _ => (b.w j).ge (fun _ => flag_nonneg _))
  intro j _
  rw [r.equal]
  apply Law.mono
  intro i
  by_cases h : b.inner s ρ j (r.up j i)
  · have hn : t.inner s ρ j i := ⟨h.1.trans (r.left j i),(r.right j i).trans h.2⟩
    simp [flag_yes h,flag_yes hn]
  · rw [flag_no h]
    exact flag_nonneg _

/-- Local contract for the partition routine. No fixed point, certificate,
recovered game law or successful query occurs in these fields. -/
structure Prepared (P : Problem J) (b : State J) where
  t : State J
  split : Subdivision b t
  a : Atoms J (Fin t.N)
  rep : ∀ j i, t.lo j i ≤ a.u j i ∧ a.u j i ≤ t.hi j i
  ne : ℕ
  nc : ℕ
  grid : Grid P a t.w (Fin ne)
  frame : Frame grid (Fin nc)

namespace Prepared
variable {b : State J} (r : Prepared P b)

def steps := Params.degree (P.ζ / (Fintype.card J:ℝ) / ((r.grid.S:ℝ)*(r.grid.S+1)+1))

omit [Nonempty J] [DecidableEq J] in
theorem steps_ok_aux {a v : ℝ} (ha : 0 ≤ a) (hv : 0 < v) :
    a*(1/2:ℝ)^Params.degree (v/(a+1)) ≤ v := by
  have h := Params.degree_ok (by positivity : 0 < v/(a+1))
  rw [le_div_iff₀ (by positivity)] at h
  linarith [show 0 ≤ (1/2:ℝ)^Params.degree (v/(a+1)) by positivity]

omit [DecidableEq J] in
theorem enough : Region.Enough r.grid r.steps := by
  have hd : 0 < (Fintype.card J:ℝ) := by exact_mod_cast Fintype.card_pos
  exact steps_ok_aux (by positivity) (div_pos P.zeta_pos hd)

def query (x : J → ℝ) :=
  ∃ k hk q, x = (r.frame.cell k hk).query r.steps q

def after (w' : J → Law (Fin r.t.N)) (h : Failed P r.a r.t.w w') : State J where
  N := r.t.N
  m := r.t.m
  w := w'
  zero := by
    intro j i eq
    cases h with
    | round g z l hl upd =>
      rw [upd j i,r.t.zero j i eq,zero_mul,zero_div]

omit [Nonempty J] [DecidableEq J] in
theorem near {s : J → ℝ} {y} (h : r.t.whole s P.ρ y) :
    P.close s (r.a.point y) := by
  intro j
  have hl := (h j).1.trans (r.rep j (y j)).1
  have hh := (r.rep j (y j)).2.trans (h j).2
  rw [Atoms.point,abs_le]
  constructor <;> linarith

theorem gain_bound {s : J → ℝ} (hs : InCube s) (fixed : P.F s = s)
    {w'} (h : Failed P r.a r.t.w w') :
    rexp gain * b.potential s P.ρ ≤ (r.after w' h).potential s P.ρ := by
  obtain ⟨R,hR,hw⟩ := h.progress hs fixed
  have hv : Valid r.t.w (r.t.whole s P.ρ) R :=
    ⟨hR.nonneg,fun y hy => hR.cover y (r.near hy),hR.cost⟩
  have e : w' = update hv := hw
  apply (mul_le_mul_of_nonneg_left (r.split.potential s P.ρ) (Real.exp_pos _).le).trans
  change rexp gain * mass r.t.w _ ≤ mass w' (r.t.whole s P.ρ)
  rw [e]
  exact mass_step hv

end Prepared

def Backend (ζ : ℝ) := ∀ (I : Type) [Fintype I] [Nonempty I], Nonempty (Kit I ζ)

theorem Prepared.advance {b : State J} (r : Prepared P b) (primitives : Backend P.ζ) :
    (∃ x, r.query x ∧ InCube x ∧ P.accept x) ∨ ∃ w', Failed P r.a r.t.w w' := by
  obtain ⟨j⟩ := (inferInstance : Nonempty J)
  letI : Nonempty (Fin r.nc) := ⟨r.frame.labels.tag j (r.frame.ax.atIndex j 0)⟩
  obtain ⟨K⟩ := primitives (FineKeys J r.grid.S)
  obtain ⟨L⟩ := primitives (CoarseKeys J (Fin r.nc) r.grid.S)
  obtain ⟨k,hk,q,hq⟩ | ⟨B,_,⟨R⟩⟩ := r.frame.run r.steps K r.enough L
  · exact Or.inl ⟨_,⟨k,hk,q,rfl⟩,(r.frame.cell k hk).cube r.steps r.enough q,hq⟩
  · obtain ⟨l,hscore⟩ := R.select r.frame.labels
    have hl := (R.good_iff r.frame.labels l).mpr hscore
    obtain ⟨s,hs,fix⟩ := P.fixed_point
    have hv := R.valid hl hs fix
    exact Or.inr ⟨update hv,Failed.round r.grid R l hl (fun _ _ => rfl)⟩

/-- The number counts rounds, including the last accepted query. -/
inductive Path (P : Problem J) : State J → ℕ → (J → ℝ) → Prop where
  | hit {b x} (r : Prepared P b) (q : r.query x) (hx : InCube x) (ok : P.accept x) :
      Path P b 1 x
  | next {b n x} (r : Prepared P b) {w' : J → Law (Fin r.t.N)} (h : Failed P r.a r.t.w w')
      (tail : Path P (r.after w' h) n x) : Path P b (n+1) x

omit [Nonempty J] [DecidableEq J] in
theorem Path.accepts {b : State J} {n x} (h : Path P b n x) : InCube x ∧ P.accept x := by
  induction h with
  | hit _ _ hx hp => exact ⟨hx,hp⟩
  | next _ _ _ ih => exact ih

/-- Construct a finite path by repeated calls to the two games. -/
theorem path_exists (P : Problem J) (primitives : Backend P.ζ)
    (partition : ∀ b : State J, Nonempty (Prepared P b))
    {s : J → ℝ} (hs : InCube s) (fix : P.F s = s)
    (b : State J) (n fuel : ℕ) (budget : n + fuel = P.budget)
    (hot : rexp ((n:ℝ)*gain) * P.ρ ^ Fintype.card J ≤ b.potential s P.ρ) :
    ∃ t ≤ fuel, ∃ x, Path P b t x := by
  induction fuel generalizing n b with
  | zero =>
    rw [Nat.add_zero] at budget
    subst n
    exact ((budget_exhausted _ P.rho_pos).not_ge (hot.trans (mass_le _ _))).elim
  | succ fuel ih =>
    obtain ⟨r⟩ := partition b
    obtain ⟨x,hq,hx,hp⟩ | ⟨w',h⟩ := r.advance primitives
    · exact ⟨1, Nat.succ_le_succ (Nat.zero_le _), x, .hit r hq hx hp⟩
    · have hot' := (mul_le_mul_of_nonneg_left hot (Real.exp_pos gain).le).trans
        (r.gain_bound hs fix h)
      obtain ⟨t,ht,x,tail⟩ := ih (r.after w' h) (n+1) (by omega)
        (by rw [Nat.cast_succ, add_mul, one_mul, add_comm,Real.exp_add,mul_assoc]; exact hot')
      exact ⟨t+1,Nat.succ_le_succ ht,x,.next r h tail⟩

end FixedPoint
