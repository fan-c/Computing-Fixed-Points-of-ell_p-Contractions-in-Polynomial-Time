import FixedPoint.OneWeights

/-! Count one evaluator call per candidate in a signed pool, then one
per surviving atom for the residual test. The objective LP and the
sparsification use the same previously evaluated residuals. -/
noncomputable section
open Real Finset
namespace FixedPoint.One
variable {J : Type} [Fintype J] [DecidableEq J]
  {G : Map J} {h δ β : ℝ} {o : Oracle G h δ}

def poolLimit (d : ℕ) := 2*d*(d+1)

/-- An inner walk with a counter for the evaluated candidates. -/
inductive CountedWalk (o : Oracle G h δ) (β : ℝ) : ℕ → ℝ → Cloud J → ℕ → Prop where
  | start : CountedWalk o β 0 0 (initial J) 0
  | step {n t c q} (prev : CountedWalk o β n t c q) (before : t < 1)
      (T : ℝ) (eq : T = next (Fintype.card J) G.g h t)
      (p : Law (Sign J)) (feasible : balanced o T (joint p (fun _ => c.μ)) (pool h c))
      (ν : Law (Sign J × c.A)) (compressed : balanced o T ν (pool h c))
      (card : Fintype.card ν.Support ≤ Fintype.card J+1)
      (cost : comparison (log (1+β)/h) h c ν (joint p (fun _ => c.μ))) :
      CountedWalk o β (n+1) T (compact h c ν) (q+Fintype.card (Sign J × c.A))

theorem Walk.count {n t c} (w : Walk o β n t c) : ∃ q, CountedWalk o β n t c q := by
  induction w with
  | start => exact ⟨0,.start⟩
  | step _ h T e p hp ν hv hc cost ih =>
    obtain ⟨q,hs⟩ := ih
    exact ⟨_,.step hs h T e p hp ν hv hc cost⟩

theorem CountedWalk.bound {n t c q} (w : CountedWalk o β n t c q) :
    Walk o β n t c ∧ q ≤ n*poolLimit (Fintype.card J) := by
  induction w with
  | start => exact ⟨.start,Nat.zero_le _⟩
  | step _ h T e p hp ν hv hc cost ih =>
    rw [Nat.succ_mul]
    exact ⟨.step ih.1 h T e p hp ν hv hc cost,Nat.add_le_add ih.2 ih.1.pool_size⟩

variable [Nonempty J] {P : Input J}
namespace Input

def perRound (P : Input J) :=
  P.innerLimit * poolLimit (Fintype.card J) + (Fintype.card J+1)

end Input
namespace Evaluator
variable (a : Evaluator P) {p : J → Law (Fin P.mesh)}

/-- The rightmost term in the counter charges all the final residual tests,
including any which can be skipped on early acceptance. -/
def charge (b : Round P.discounted p P.τ₀) (q : ℕ) :=
  let k := P.settings p
  let o := a.oracle p k.pos P.delta.1
  ∃ (n : ℕ) (c : Cloud J) (ν : Law c.A) (r : ℕ), n ≤ k.N ∧ OK o k.β n 1 c ∧ b.c = trimmed c ν ∧
    (∀ i, 0 < ν.w i ↔ k.α ≤ c.μ.w i) ∧
    (∃ z : ℝ, 0 < z ∧ ∀ g : c.A → ℝ, z * ν.avg g =
      ∑ i, (if k.α ≤ c.μ.w i then c.μ.w i else 0)*g i) ∧
    CountedWalk o k.β n 1 c r ∧ q = r + Fintype.card b.c.A ∧
    ∀ i, b.est i = dist₁ (a.value (P.τ₀/4) (b.x i)) (b.x i)

theorem charge_exists {b : Round P.discounted p P.τ₀} (useb : a.uses p b) :
    ∃ q, a.charge b q := by
  obtain ⟨⟨n,c,ν,hn,ok,eq,hν,hp⟩,he⟩ := useb
  obtain ⟨r,h⟩ := ok.walk.count
  exact ⟨r + Fintype.card b.c.A,n,c,ν,r,hn,ok,eq,hν,hp,h,rfl,he⟩

theorem charge_le {b : Round P.discounted p P.τ₀} {q : ℕ} (hq : a.charge b q) :
    a.uses p b ∧ q ≤ P.perRound := by
  obtain ⟨n,c,ν,r,hn,ok,eq,hν,hp,h,rfl,he⟩ := hq
  have e := h.bound.2.trans (Nat.mul_le_mul_right _ (hn.trans_eq (P.same_limits p).1))
  refine ⟨⟨⟨n,c,ν,hn,ok,eq,hν,hp⟩,he⟩,Nat.add_le_add e ?_⟩
  rw [eq]
  exact (Fintype.card_subtype_le _).trans ok.small

inductive Counted (a : Evaluator P) :
    (J → Law (Fin P.mesh)) → ℕ → (J → ℝ) → ℕ → Prop where
  | done {p y q} (b : Round P.discounted p P.τ₀) (hq : a.charge b q)
      (i : b.c.A) (accept : b.est i ≤ 3*P.τ₀/4)
      (dy : Dyadic y) (cube : InCube y) (near : dist₁ y (b.x i) ≤ P.τ₀/16) :
      Counted a p 1 y q
  | next {p n y q r} (b : Round P.discounted p P.τ₀) (hq : a.charge b q)
      (bad : b.fail) (tail : Counted a b.update n y r) : Counted a p (n+1) y (q+r)

theorem count {n y} (e : Execution P.discounted P.τ₀ a.uses p n y) :
    ∃ q, a.Counted p n y q := by
  induction e with
  | done b useb i accept dy cube near =>
    obtain ⟨q,hq⟩ := a.charge_exists useb
    exact ⟨q,.done b hq i accept dy cube near⟩
  | next b useb bad _ ih =>
    obtain ⟨q,hq⟩ := a.charge_exists useb
    obtain ⟨r,hr⟩ := ih
    exact ⟨q+r,.next b hq bad hr⟩

theorem accounted {n y q} (e : a.Counted p n y q) :
    Execution P.discounted P.τ₀ a.uses p n y ∧ q ≤ n * P.perRound := by
  induction e with
  | done b hq i accept dy cube near =>
    rw [one_mul]
    exact ⟨.done b (a.charge_le hq).1 i accept dy cube near,(a.charge_le hq).2⟩
  | next b hq bad _ ih =>
    rw [Nat.succ_mul,add_comm _ P.perRound]
    exact ⟨.next b (a.charge_le hq).1 bad ih.1,Nat.add_le_add (a.charge_le hq).2 ih.2⟩

theorem counted_sound {n y q} (e : a.Counted (fun _ => uniform P.mesh) n y q) :
    n ≤ limit (Fintype.card J) P.mesh ∧ Dyadic y ∧ InCube y ∧ dist₁ (P.F y) y ≤ P.ε ∧
      q ≤ P.queries ∧ (q:ℝ) ≤ P.base.x ^ 69 := by
  obtain ⟨ex,hq⟩ := a.accounted e
  obtain ⟨hn,dy,hx,hr⟩ := P.soundness ex
  have ht : q ≤ P.queries := hq.trans (Nat.mul_le_mul_right _ hn)
  exact ⟨hn,dy,hx,hr,ht,(Nat.cast_le.mpr ht).trans P.query_size.upper⟩

theorem counted_solve :
    ∃ n y q, a.Counted (fun _ => uniform P.mesh) n y q ∧ n ≤ limit (Fintype.card J) P.mesh ∧
      Dyadic y ∧ InCube y ∧ dist₁ (P.F y) y ≤ P.ε ∧
      q ≤ P.queries ∧ (q:ℝ) ≤ P.base.x ^ 69 := by
  obtain ⟨n,_,y,e,_⟩ := a.solve
  obtain ⟨q,h⟩ := a.count e
  exact ⟨n,y,q,h,a.counted_sound h⟩

end Evaluator
end FixedPoint.One
