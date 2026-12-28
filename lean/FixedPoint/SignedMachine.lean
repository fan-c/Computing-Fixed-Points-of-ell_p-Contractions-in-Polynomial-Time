import FixedPoint.Simplex
import FixedPoint.Work
import FixedPoint.Invoices

/-! A bounded, forward signed walk parameterized by an ordinary exact LP
solver. Its data are time, sparse cloud and counters. The proofs of
feasibility are erased, in particular the separation proof in shift_LP. -/
noncomputable section
open Finset Real
namespace FixedPoint.One.Machine

variable {J : Type} [Fintype J] [Nonempty J] [DecidableEq J]
  {G : Map J} {δ : ℝ} (L : Simplex.Solver)
  (k : Config (Fintype.card J) G.g δ) (o : Oracle G k.h δ)

/-- Independence gives a feasible comparison law. It is used only
inside proofs and does not invoke an auxiliary optimization oracle. -/
theorem witness {n t c} (h : OK o k.β n t c) :
    ∃ p : Law (Sign J), balanced o (next (Fintype.card J) G.g k.h t)
      (joint p (fun _ => c.μ)) (pool k.h c) := by
  obtain ⟨p,hp⟩ := shift_LP o k.pos k.le c.μ c.z h.time.1 h.time.2 h.bal
  exact ⟨p,fun j => (joint_avg _ _ _).trans (hp j)⟩

/-- A full-pool LP followed by coordinate minimizations on its optimal
face. The first law also supplies the cap used by the reductions. -/
def optimize {n t c} (h : OK o k.β n t c)
    (v : Sign J × c.A → J → ℝ)
    (hv : v = fun i => residual o (next (Fintype.card J) G.g k.h t) (pool k.h c i)) :
    {pair : Law (Sign J × c.A) × Law (Sign J × c.A) //
      balanced o (next (Fintype.card J) G.g k.h t) pair.2 (pool k.h c) ∧
      pair.2.Basic v ∧
      ∀ σ, balanced o (next (Fintype.card J) G.g k.h t) σ (pool k.h c) →
        loss (log (1+k.β)/k.h) k.h c pair.2 ≤ loss (log (1+k.β)/k.h) k.h c σ} := by
  let T := next (Fintype.card J) G.g k.h t
  let r := log (1+k.β)/k.h
  let pen := (Counting.priorTable c r k.h).val
  let D : Simplex.Data (Sign J × c.A) J := ⟨v,fun _ => 0,fun _ => 0,0⟩
  have feasible (σ : Law (Sign J × c.A)) (hs : balanced o T σ (pool k.h c)) :
      D.feasible univ σ := by
    unfold D
    rw [hv]
    exact ⟨⟨hs,(σ.const 0).le⟩,subset_univ _⟩
  have f : ∃ σ, D.feasible univ σ := by
    obtain ⟨p,hp⟩ := witness k o h
    exact ⟨_,feasible _ hp⟩
  let μ := L.solve D univ pen f
  let E : Simplex.Data (Sign J × c.A) J :=
    ⟨v,fun _ => 0,pen,(Counting.cap μ.val pen).val⟩
  let x : {σ // E.valid σ} := ⟨μ.val,μ.property.1.1.1,le_rfl⟩
  let z := Simplex.prune L E x
  refine ⟨(μ.val,z.val),?_,Simplex.prune_basic L E x,?_⟩
  · intro j
    have e : z.val.avg (fun i => v i j) = 0 := z.property.1 j
    simp only [hv] at e
    exact e
  · intro σ hs
    have a : z.val.avg pen ≤ μ.val.avg pen := z.property.2
    have b := a.trans (μ.property.2 σ (feasible σ hs))
    unfold pen at b
    rw [Counting.prior_eq] at b
    exact sub_le_sub b le_rfl

omit [Nonempty J] in
/-- Repeated candidates require no tie breaking. A basic solution cannot
give positive weight to two copies of the same point. -/
theorem distinct {c : Cloud J} {T : ℝ} (ν : Law (Sign J × c.A))
    (hb : ν.Basic (fun i => residual o T (pool k.h c i))) :
    Function.Injective (compact k.h c ν).z := by
  intro i j he
  apply (show LinearIndependent ℝ _ from hb).injective
  change pool k.h c i.val = pool k.h c j.val at he
  exact congrArg (fun y => ((1 : ℝ), residual o T y)) he

structure Slot (cap : ℕ) where
  n : ℕ
  t : ℝ
  c : Cloud J
  q : ℕ
  lp : ℕ
  ops : ℕ
  bill : Receipt (Fintype.card J) q lp ops
  bound : ops ≤ cap * Cost.signed (Fintype.card J) (poolLimit (Fintype.card J))
  ok : OK o k.β n t c
  counted : CountedWalk o k.β n t c q
  programs : lp = n + q
  ticks : n ≤ cap
  progress : t = 1 ∨ n = cap ∧ gap G.g t ≤ rexp (-(cap:ℝ)*k.h/(8*Fintype.card J))

def start : Slot k o 0 :=
  ⟨0,0,initial J,0,0,0,beginWalk _,Nat.zero_le _,start_ok o k.β,.start,rfl,le_rfl,Or.inr ⟨rfl,by simp [gap]⟩⟩

def tick {cap : ℕ} (s : Slot k o cap) : Slot k o (cap+1) := by
  by_cases stop : s.t = 1
  · refine ⟨s.n,s.t,s.c,s.q,s.lp,s.ops+1,idle s.bill,?_,s.ok,s.counted,s.programs,Nat.le_succ_of_le s.ticks,Or.inl stop⟩
    rw [Nat.succ_mul]
    exact Nat.add_le_add s.bound (by unfold Cost.signed;omega)
  have ht := lt_of_le_of_ne s.ok.time.2 stop
  let T := next (Fintype.card J) G.g k.h s.t
  let v := (Counting.samples o T s.c).val
  let opt := optimize L k o s.ok v rfl
  let μ := opt.val.1
  let ν := opt.val.2
  have hbal : balanced o T ν (pool k.h s.c) := opt.property.1
  have card := opt.property.2.1.card
  have cost := opt.property.2.2
  have hd : 1 ≤ (Fintype.card J:ℝ) := by exact_mod_cast Fintype.card_pos
  obtain ⟨hl,hr,_⟩ := next_spec hd G.pos G.half k.pos k.le ht.le
  let c := compact k.h s.c ν
  let m := Fintype.card (Sign J × s.c.A)
  let calls := Simplex.sweepCalls (univ : Finset (Sign J × s.c.A)).toList
  let expense := Counting.advanceOps o T s.c (log (1+k.β)/k.h) μ
  refine ⟨s.n+1,T,c,s.q+m,s.lp+1+calls,s.ops+expense,
    issued s.bill s.ok.walk.pool_size (Simplex.prune_calls _)
      (Counting.samples o T s.c).ops
      (Counting.priorTable s.c (log (1+k.β)/k.h) k.h).ops
      ((Counting.cap μ (Counting.priorTable s.c (log (1+k.β)/k.h) k.h).val).ops + 2*m*m + 4*m),?_,
    ⟨?_,
     ⟨s.ok.time.1.trans hl,hr⟩,card,?_,?_,?_⟩,
    ?_,
    ?_,Nat.succ_le_succ s.ticks,?_⟩
  · rw [Nat.succ_mul]
    exact Nat.add_le_add s.bound (Counting.advance_bound _ _ _ _ _ s.ok.walk.pool_size)
  · obtain ⟨p,hp⟩ := witness k o s.ok
    exact .step s.ok.walk ht T rfl p hp ν hbal card (.inr (cost _ hp))
  · intro j
    exact (ν.sum_support (fun i => residual o T (pool k.h s.c i) j)).trans (hbal j)
  · intro i
    change dist₁ (move k.h (s.c.z i.val.2) i.val.1) 0 ≤ _
    apply (triangle _ (s.c.z i.val.2) _).trans
    rw [moved k.pos,Nat.cast_succ]
    linarith [s.ok.range i.val.2]
  · apply le_trans (restrict_moment (log (1+k.β)/k.h) ν (pool k.h s.c)).le
    obtain ⟨p,hp⟩ := witness k o s.ok
    have le := (linearization (log (1+k.β)/k.h) k.h s.c ν).trans
      ((cost _ hp).trans (shifted_loss k.beta k.pos s.c p))
    rw [Nat.cast_succ]
    linarith [s.ok.bound]
  · obtain ⟨p,hp⟩ := witness k o s.ok
    exact .step s.counted ht T rfl p hp ν hbal card (.inr (cost _ hp))
  · have e : calls = m := Simplex.prune_calls _
    rw [s.programs,e]
    omega
  · rcases hr.eq_or_lt with he|he
    · exact Or.inl he
    obtain ⟨hn,hb⟩ := s.progress.resolve_left stop
    refine Or.inr ⟨congrArg Nat.succ hn,
      (schedule (by linarith : 0 < (Fintype.card J:ℝ)) G.half k.pos ht.le G.pos he).trans ?_⟩
    apply (mul_le_mul_of_nonneg_right hb (Real.exp_pos _).le).trans_eq
    rw [← Real.exp_add,Nat.cast_succ]
    congr 1
    ring

def run : (cap : ℕ) → Slot k o cap
  | 0 => start k o
  | n+1 => tick L k o (run n)

theorem finished (s : Slot k o k.N) : s.t = 1 := by
  rcases s.progress with ht | ⟨_,hb⟩
  · exact ht
  have h := Real.log_le_log G.pos ((gap_ge G.half s.ok.time.2).trans hb)
  have hd : 0 < (Fintype.card J:ℝ) := by exact_mod_cast Fintype.card_pos
  rw [Real.log_exp,le_div_iff₀ (by positivity)] at h
  have hk := k.steps
  rw [one_div,Real.log_inv] at hk
  linarith

/-- The LP counter includes all the coordinate minimizations. -/
theorem run_spec :
    let s := run L k o k.N
    OK o k.β s.n 1 s.c ∧ CountedWalk o k.β s.n 1 s.c s.q ∧ s.n ≤ k.N ∧
      s.q ≤ s.n*poolLimit (Fintype.card J) ∧ s.lp = s.n + s.q := by
  intro s
  have ok := s.ok
  have w := s.counted
  rw [finished k o s] at ok w
  exact ⟨ok,w,s.ticks,w.bound.2,s.programs⟩

end FixedPoint.One.Machine
