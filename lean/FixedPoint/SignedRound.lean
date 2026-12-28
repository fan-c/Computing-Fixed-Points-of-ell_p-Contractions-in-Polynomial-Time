import FixedPoint.SignedMachine
import FixedPoint.FinishArithmetic

/-! A complete round from the current laws. All finite minima use the same
scan, with ties going to the last minimum in the fixed traversal. -/
noncomputable section
open Finset Real
namespace FixedPoint.One.Machine

section Scan
variable {A : Type} [Fintype A]

def scan (f : A → ℝ) : A → List A → A
  | a, [] => a
  | a, b :: rest => scan f (if f b ≤ f a then b else a) rest

omit [Fintype A] in
theorem scan_spec (f : A → ℝ) (a : A) (l : List A) :
    f (scan f a l) ≤ f a ∧ ∀ b ∈ l, f (scan f a l) ≤ f b := by
  induction l generalizing a with
  | nil => exact ⟨le_rfl,by simp⟩
  | cons b l ih =>
    let c := if f b ≤ f a then b else a
    have h : f c ≤ f a ∧ f c ≤ f b := by
      dsimp [c]
      split
      · exact ⟨by assumption,le_rfl⟩
      · exact ⟨le_rfl,le_of_not_ge (by assumption)⟩
    obtain ⟨le,all⟩ := ih c
    refine ⟨le.trans h.1,fun i hi => ?_⟩
    rcases List.mem_cons.mp hi with rfl|t
    · exact le.trans h.2
    · exact all i t

def minimum (μ : Law A) (f : A → ℝ) : {a : A // ∀ i, f a ≤ f i} := by
  let l := (univ : Finset A).toList
  have ne : l ≠ [] := by
    obtain ⟨i,_,_⟩ := μ.exists_le (fun _ => 0)
    have hi : i ∈ l := by simp [l]
    intro h
    simp [h] at hi
  exact ⟨scan f (l.head ne) l,fun i => (scan_spec f _ l).2 i (by simp [l])⟩

/-- Threshold and proportional renormalization by an explicit sum. -/
def retain (μ : Law A) {α : ℝ} (hα : 0 < α) (hs : (Fintype.card A:ℝ)*α ≤ 1/2) :
    {ν : Law A // (∀ i, 0 < ν.w i ↔ α ≤ μ.w i) ∧
      ∃ p : ℝ, 1/2 ≤ p ∧ ∀ f : A → ℝ, p * ν.avg f =
        ∑ i, (if α ≤ μ.w i then μ.w i else 0)*f i} := by
  let w := fun i => if α ≤ μ.w i then μ.w i else 0
  let p := ∑ i, w i
  have hp : 1/2 ≤ p := by
    have e (i) : μ.w i - α ≤ w i := by unfold w;split <;> linarith
    have b : 1-Fintype.card A*α ≤ p := by
      simpa [sum_sub_distrib,μ.total,p] using sum_le_sum (s := univ) fun i _ => e i
    linarith
  have h : 0 < p := by linarith
  have hn (i) : 0 ≤ w i := by unfold w;split <;> simp [μ.pos]
  let ν : Law A := ⟨fun i => w i/p,fun i => div_nonneg (hn i) h.le,
    by rw [← sum_div];exact div_self h.ne'⟩
  refine ⟨ν,fun i => ?_,p,hp,fun f => ?_⟩
  · by_cases hi : α ≤ μ.w i
    · exact iff_of_true (show 0 < w i/p from div_pos (by simp [w,hi,hα.trans_le hi]) h) hi
    · simp [ν,w,hi]
  · simp only [Law.avg,mul_sum]
    exact sum_congr rfl fun i _ => by
      change p * (w i / p * f i) = w i * f i
      rw [← mul_assoc,mul_div_cancel₀ _ h.ne']

end Scan

variable {J : Type} [Fintype J] [Nonempty J] [DecidableEq J]
  {G : Map J} {δ : ℝ} (L : Simplex.Solver)
  (k : Config (Fintype.card J) G.g δ) (o : Oracle G k.h δ)

structure Batch where
  b : Cloud J
  produced : Produced k o b
  spec : Concentrated G δ b
  q : ℕ
  lp : ℕ
  ops : ℕ
  bill : Receipt (Fintype.card J) q lp ops
  ops_bound : ops ≤ k.N * Cost.signed (Fintype.card J) (poolLimit (Fintype.card J))
  data : ∃ (n : ℕ) (c : Cloud J) (ν : Law c.A),
    n ≤ k.N ∧ OK o k.β n 1 c ∧ b = trimmed c ν ∧
    (∀ i, 0 < ν.w i ↔ k.α ≤ c.μ.w i) ∧
    (∃ p : ℝ, 0 < p ∧ ∀ f : c.A → ℝ, p * ν.avg f =
      ∑ i, (if k.α ≤ c.μ.w i then c.μ.w i else 0)*f i) ∧
    CountedWalk o k.β n 1 c q ∧ lp = n + q

def batch (hd : 0 < δ) : Batch k o := by
  let a := run L k o k.N
  let c := a.c
  obtain ⟨hc,w,hn,_,pr⟩ := run_spec L k o
  have hcard : (Fintype.card c.A:ℝ) ≤ (Fintype.card J:ℝ)+1 := by exact_mod_cast hc.small
  have hα := mul_le_mul_of_nonneg_right hcard k.alpha.le
  let z := retain c.μ k.alpha (hα.trans k.small)
  let ν := z.val
  have hν : ∀ i, 0 < ν.w i ↔ k.α ≤ c.μ.w i := z.property.1
  have he : ∃ p : ℝ, 0 < p ∧ ∀ f : c.A → ℝ, p * ν.avg f =
      ∑ i, (if k.α ≤ c.μ.w i then c.μ.w i else 0)*f i := by
    obtain ⟨p,hp,e⟩ := z.property.2
    exact ⟨p,by linarith,e⟩
  refine ⟨trimmed c ν,⟨a.n,c,ν,hn,hc,rfl,hν,he⟩,?_,a.q,a.lp,a.ops,a.bill,a.bound,
    ⟨a.n,c,ν,hn,hc,rfl,hν,he,w,pr⟩⟩
  refine ⟨(Fintype.card_subtype_le _).trans hc.small,fun _ => clipped _,?_,?_⟩
  · intro u v
    have hr : 0 < log (1+k.β)/k.h :=
      div_pos (Real.log_pos (by linarith [k.beta])) k.pos
    apply le_of_mul_le_mul_left _ hr
    refine (widths c.μ c.z hr k.alpha (fun j => (u j).val) (fun j => (v j).val)
      (fun j => (hν _).mp (u j).property) (fun j => (hν _).mp (v j).property)).trans ?_
    exact (add_le_add (hc.bound.trans (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr hn) (sq_nonneg _))) le_rfl).trans k.cost
  · intro s hs comp
    obtain ⟨p,hp,eq⟩ := z.property.2
    have hx := (mul_le_mul_of_nonneg_right hα
      (show 0 ≤ (Fintype.card J:ℝ)+k.D by linarith [k.large])).trans k.tail
    have hz (i) := (hc.range i).trans
      ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn) k.pos.le).trans k.max)
    have hb := trunc_balance o k.alpha eq hp (by linarith [k.large])
      hd hx c.z hz hc.bal s hs
    apply (ν.onSupport.mono (fun i => compare o hs (c.z i.val) (comp i))).trans
    rw [Law.add,Law.const]
    have e : ν.onSupport.avg (fun i => ∑ j, residual o 1 (c.z i.val) j*s j) =
        ν.avg (fun i => ∑ j, residual o 1 (c.z i) j*s j) :=
      ν.sum_support (fun i => ∑ j, residual o 1 (c.z i) j*s j)
    rw [e]
    linarith [o.hd]

variable {P : Input J} (a : Evaluator P)

structure Pass (p : J → Law (Fin P.mesh)) (t : ℕ) where
  b : Round P.discounted p P.τ₀
  q : ℕ
  lp : ℕ
  tested : b.c.A → J → ℝ
  grid : ∀ i, tested i = roundTo (bits (Fintype.card J) (P.τ₀/4)) (b.x i)
  ops : ℕ
  bill : Receipt (Fintype.card J) q lp ops
  ops_bound : ops ≤ P.innerLimit * Cost.signed (Fintype.card J) (poolLimit (Fintype.card J)) +
    q * Cost.point (Fintype.card J) t P.depth
  charge : a.charge b q
  count : lp ≤ P.innerLimit + q

def pass {p : J → Law (Fin P.mesh)} {t : ℕ} (s : Bands.Memory P p t) : Pass a p t := by
  let cfg := P.settings p
  let oracle := Counting.oracle s a
  let z := batch L cfg oracle P.delta.1
  let c := z.b
  let lo := fun j => minimum c.μ (fun i => c.z i j)
  let hi := fun j => minimum c.μ (fun i => -c.z i j)
  let tests := Scalar.table (fun i => Counting.inspect s a (c.z i))
  have hi' (i : c.A) := Counting.inspect_eq s a (z.spec.cube i)
  let b : Round P.discounted p P.τ₀ :=
    ⟨c,⟨cfg,oracle,z.produced⟩,z.spec,fun j => (lo j).val,fun j => (hi j).val,
      fun j i => (lo j).property i,fun j i => neg_le_neg_iff.mp ((hi j).property i),
      fun i => (tests.val i).2,
      fun i => by
        dsimp only
        rw [show tests.val i = _ from hi' i]
        exact a.test P.tau.1 (phys_cube p (z.spec.cube i))⟩
  let cost := z.ops + z.q * Cost.point (Fintype.card J) t P.depth + tests.ops
  refine ⟨b,z.q+Fintype.card c.A,z.lp,fun i => (tests.val i).1,
    fun i => congrArg Prod.fst (hi' i),cost,
    inspected z.bill (Fintype.card c.A) (Cost.point (Fintype.card J) t P.depth) tests.ops,?_,?_,?_⟩
  · have hc := z.ops_bound
    rw [show cfg.N = P.innerLimit from (P.same_limits p).1] at hc
    rw [Nat.add_mul,← Nat.add_assoc]
    exact Nat.add_le_add (Nat.add_le_add_right hc _)
      (Scalar.table_ops fun i => Counting.inspect_ops s a (c.z i))
  · obtain ⟨n,d,ν,hn,ok,e,u,v,w,_⟩ := z.data
    unfold oracle at ok w
    simp only [Counting.oracle_eq] at ok w
    refine ⟨n,d,ν,z.q,hn,ok,e,u,v,w,rfl,?_⟩
    intro i
    exact congrArg Prod.snd (hi' i)
  · obtain ⟨n,_,_,hn,_,_,_,_,_,pr⟩ := z.data
    rw [pr]
    exact Nat.add_le_add (hn.trans_eq (P.same_limits p).1) (Nat.le_add_right _ _)

end FixedPoint.One.Machine
