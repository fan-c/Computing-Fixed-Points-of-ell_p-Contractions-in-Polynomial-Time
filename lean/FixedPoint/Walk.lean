import FixedPoint.Moments

/-! Certified signed walks. The support after every step is reindexed on
its positive entries, so the next pool contains at most 2d(d+1) indices. -/
noncomputable section
open Finset Real
namespace FixedPoint.One

structure Cloud (J : Type) where
  A : Type
  [finite : Fintype A]
  μ : Law A
  z : A → J → ℝ

attribute [instance] Cloud.finite
variable {J : Type} [Fintype J] [Nonempty J] [DecidableEq J]
  {G : Map J} {h δ β : ℝ} (o : Oracle G h δ)

def initial (J : Type) : Cloud J :=
  { A := Unit, μ := ⟨fun _ => 1, fun _ => zero_le_one, by simp⟩,z := fun _ _ => 0 }

def pool (h : ℝ) (c : Cloud J) (p : Sign J × c.A) := move h (c.z p.2) p.1
def compact (h : ℝ) (c : Cloud J) (ν : Law (Sign J × c.A)) : Cloud J :=
  { A := ν.Support, μ := ν.onSupport, z := fun i => pool h c i.val }

/-! The objective of the homotopy LP in the ℓ₁ paper (linear-objective).
The variables index the *entire* signed pool. The denominator is always
computed at the preceding cloud. -/
def prior (r h : ℝ) (c : Cloud J) (i : Sign J × c.A) :=
  ∑ s : Sign J, M r (pool h c) s i * (c.μ.avg (M r c.z s))⁻¹

def loss (r h : ℝ) (c : Cloud J) (ν : Law (Sign J × c.A)) :=
  ν.avg (prior r h c) - ∑ _s : Sign J, (1 : ℝ)

omit [Nonempty J] in
theorem loss_eq (r h : ℝ) (c : Cloud J) (ν : Law (Sign J × c.A)) :
    loss r h c ν = -2*(Fintype.card J : ℝ) +
      ∑ s : Sign J, ν.avg (M r (pool h c) s) / c.μ.avg (M r c.z s) := by
  unfold loss prior
  simp only [Law.sum,Law.right,sum_const,card_univ,
    Fintype.card_prod,Fintype.card_bool,div_eq_mul_inv]
  ring

omit [Nonempty J] in
theorem linearization (r h : ℝ) (c : Cloud J) (ν : Law (Sign J × c.A)) :
    potential r ν (pool h c) - potential r c.μ c.z ≤ loss r h c ν := by
  unfold loss prior
  simp only [Law.sum,Law.right,potential,← sum_sub_distrib]
  apply sum_le_sum
  intro s _
  have hp := moment_pos r c.μ c.z s
  have hq := moment_pos r ν (pool h c) s
  rw [← Real.log_div hq.ne' hp.ne',← div_eq_mul_inv]
  exact Real.log_le_sub_one_of_pos (div_pos hq hp)

omit [Nonempty J] in
theorem shifted_loss (hb : 0 < β) (hh : 0 < h) (c : Cloud J) (p : Law (Sign J)) :
    loss (log (1+β)/h) h c (joint p (fun _ => c.μ)) ≤ β^2 := by
  let r := log (1+β)/h
  have he (s : Sign J) :
      (joint p (fun _ => c.μ)).avg (M r (pool h c) s) =
        c.μ.avg (M r c.z s) * p.avg (factor (1+β) s) := by
    have hf (a : Sign J) (i : c.A) :
        M r (pool h c) s (a,i) = M r c.z s i * factor (1+β) s a := by
      rw [M,M,factor,← Real.exp_add]
      congr 1
      dsimp only [pool,move,r];field_simp
    rw [joint_avg]
    simp only [hf,Law.right,Law.scale]
  apply le_trans _ (p.le (sum_factor hb))
  change loss r h c _ ≤ _
  unfold loss prior
  simp only [Law.sum,Law.right,he,Law.sub,Law.const,← sum_sub_distrib]
  apply sum_le_sum
  intro s _
  rw [mul_comm (c.μ.avg _),mul_assoc,mul_inv_cancel₀ (moment_pos _ _ _ _).ne',mul_one]

/-- Historical support reductions and full-pool tangent optima use
different comparison certificates. Only the latter are used by Machine. -/
def comparison (r h : ℝ) (c : Cloud J) (ν μ : Law (Sign J × c.A)) :=
  potential r ν (pool h c) ≤ potential r μ (pool h c) ∨
  loss r h c ν ≤ loss r h c μ

inductive Walk (o : Oracle G h δ) (β : ℝ) : ℕ → ℝ → Cloud J → Prop where
  | start : Walk o β 0 0 (initial J)
  | step {n t c} (prev : Walk o β n t c) (before : t < 1)
      (T : ℝ) (eq : T = next (Fintype.card J) G.g h t)
      (p : Law (Sign J)) (feasible : balanced o T (joint p (fun _ => c.μ)) (pool h c))
      (ν : Law (Sign J × c.A)) (compressed : balanced o T ν (pool h c))
      (card : Fintype.card ν.Support ≤ Fintype.card J + 1)
      (cost : comparison (log (1+β)/h) h c ν (joint p (fun _ => c.μ))) :
      Walk o β (n+1) T (compact h c ν)

structure OK (o : Oracle G h δ) (β : ℝ) (n : ℕ) (t : ℝ) (c : Cloud J) : Prop where
  walk : Walk o β n t c
  time : 0 ≤ t ∧ t ≤ 1
  small : Fintype.card c.A ≤ Fintype.card J+1
  bal : balanced o t c.μ c.z
  range : ∀ i, dist₁ (c.z i) 0 ≤ n*h
  bound : potential (log (1+β)/h) c.μ c.z ≤ n * β^2

omit [Nonempty J] [DecidableEq J] in
theorem schedule {d g t : ℝ} (hd : 0 < d) (hg : g ≤ 1/2) (hh : 0 < h)
    (ht : t ≤ 1) (hp : 0 < g) (he : next d g h t < 1) :
    gap g (next d g h t) ≤ gap g t * rexp (-h/(8*d)) := by
  have ht' : next d g h t = t+h*gap g t/(4*d) :=
    min_eq_right (le_of_not_gt fun hh => he.ne (min_eq_left hh.le))
  have hk := hp.trans_le (gap_ge hg ht)
  have h₁ : gap g (next d g h t) = gap g t * (1 - h*(1-g)/(4*d)) := by
    rw [ht'];unfold gap;ring
  rw [h₁]
  apply mul_le_mul_of_nonneg_left _ hk.le
  refine le_trans ?_ (Real.add_one_le_exp _)
  have h₂ : h/(8*d) ≤ h*(1-g)/(4*d) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hg (mul_pos hh hd).le]
  rw [neg_div]
  linarith

omit [Nonempty J] in
theorem start_ok (β : ℝ) : OK o β 0 0 (initial J) := by
  refine ⟨.start,⟨le_rfl,zero_le_one⟩,by simp [initial],?_,?_,?_⟩
  · intro j;simp [initial,residual,Law.avg]
  · intro i;simp [initial,dist₁]
  · simp [potential,M,initial,Law.avg]

theorem advance (hh : 0 < h) (hh' : h ≤ 1) (hb : 0 < β)
    {n t c} (hc : OK o β n t c) (ht : t < 1) :
    ∃ c', OK o β (n+1) (next (Fintype.card J) G.g h t) c' := by
  let T := next (Fintype.card J) G.g h t
  have hd : 1 ≤ (Fintype.card J:ℝ) := by exact_mod_cast Fintype.card_pos
  obtain ⟨p,hp⟩ := shift_LP o hh hh' c.μ c.z hc.time.1 ht.le hc.bal
  let μ := joint p (fun _ => c.μ)
  have hp' : balanced o T μ (pool h c) := fun j => (joint_avg _ _ _).trans (hp j)
  obtain ⟨ν,card,hν,hcost⟩ := prune (log (1+β)/h) μ (pool h c)
    (fun i => residual o T (pool h c i))
  have hbal : balanced o T ν (pool h c) := fun j => (hν j).trans (hp' j)
  obtain ⟨hl,hr,_⟩ := next_spec hd G.pos G.half hh hh' ht.le
  refine ⟨compact h c ν, .step hc.walk ht T rfl p hp' ν hbal card (.inl hcost),
    ⟨hc.time.1.trans hl,hr⟩,card,?_,?_,?_⟩
  · intro j
    exact (ν.sum_support (fun i => residual o T (pool h c i) j)).trans (hbal j)
  · intro i
    change dist₁ (move h (c.z i.val.2) i.val.1) 0 ≤ _
    apply (triangle _ (c.z i.val.2) _).trans
    rw [moved hh,Nat.cast_succ]
    linarith [hc.range i.val.2]
  · apply le_trans (restrict_moment (log (1+β)/h) ν (pool h c)).le
    refine hcost.trans ((growth hb hh c.μ c.z p).trans ?_)
    rw [Nat.cast_succ]
    linarith [hc.bound]

theorem reach (hh : 0 < h) (hh' : h ≤ 1) (hb : 0 < β) (N : ℕ) :
    ∃ n ≤ N, ∃ t c, OK o β n t c ∧ (t = 1 ∨ n = N ∧
      gap G.g t ≤ rexp (-(N:ℝ)*h/(8*Fintype.card J))) := by
  induction N with
  | zero => exact ⟨0,le_rfl,0,initial J,start_ok o β,Or.inr ⟨rfl,by simp [gap]⟩⟩
  | succ N ih =>
    obtain ⟨n,hn,t,c,hc,h⟩ := ih
    rcases hc.time.2.eq_or_lt with ht|ht
    · exact ⟨n,Nat.le_succ_of_le hn,t,c,hc,Or.inl ht⟩
    obtain ⟨rfl,bound⟩ := h.resolve_left ht.ne
    obtain ⟨b,hok⟩ := advance o hh hh' hb hc ht
    refine ⟨n+1,le_rfl,_,b,hok,?_⟩
    rcases hok.time.2.eq_or_lt with he|he
    · exact Or.inl he
    have hd : 0 < (Fintype.card J:ℝ) := by exact_mod_cast Fintype.card_pos
    right
    refine ⟨rfl,(schedule hd G.half hh ht.le G.pos he).trans ?_⟩
    apply (mul_le_mul_of_nonneg_right bound (Real.exp_pos _).le).trans_eq
    rw [← Real.exp_add,Nat.cast_succ]
    congr 1
    ring

theorem finish (hh : 0 < h) (hh' : h ≤ 1) (hb : 0 < β) (N : ℕ)
    (hN : 8*(Fintype.card J:ℝ)*log (1/G.g) < N*h) :
    ∃ n ≤ N, ∃ c, OK o β n 1 c := by
  obtain ⟨n,hn,t,c,hc,ht⟩ := reach o hh hh' hb N
  obtain rfl|h := ht
  · exact ⟨n,hn,c,hc⟩
  have he := (gap_ge G.half hc.time.2).trans h.2
  have hd : 0 < (Fintype.card J:ℝ) := by exact_mod_cast Fintype.card_pos
  have hl := Real.log_le_log G.pos he
  rw [Real.log_exp,le_div_iff₀ (by positivity)] at hl
  rw [one_div,Real.log_inv] at hN
  linarith

end FixedPoint.One
