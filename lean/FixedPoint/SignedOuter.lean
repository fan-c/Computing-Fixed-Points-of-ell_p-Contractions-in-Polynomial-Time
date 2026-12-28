import FixedPoint.SignedRound

/-! Bounded outer loop. A proof-only contradiction disposes of exhausted
fuel. No data from a fixed point or a continuation are inputs to a pass. -/
noncomputable section
open Finset Real
namespace FixedPoint.One
variable {J : Type} [Fintype J] [Nonempty J] [DecidableEq J]
  {P : Input J}

namespace Input

def exactEvaluator (P : Input J) : Evaluator P where
  read _ := P.F
  error _ _ _ _ _ := by rw [sub_self,abs_zero];positivity

def programs (P : Input J) := limit (Fintype.card J) P.mesh * P.innerLimit + P.queries

omit [DecidableEq J] in
theorem program_size (P : Input J) : P.base.Fits 70 P.programs := by
  have hn : P.base.Fits 52 P.innerLimit := (P.inner _).1
  unfold programs
  push_cast
  exact (P.rounds.times hn).plus P.query_size

def loopCost (P : Input J) (u : ℕ) :=
  let d := Fintype.card J
  P.innerLimit * Cost.signed d (poolLimit d) + Cost.finish d u P.levels

end Input

namespace Machine

theorem still_time {n : ℕ} {p : J → Law (Fin P.mesh)}
    (hist : History P.discounted P.τ₀ n p) : n < limit (Fintype.card J) P.mesh := by
  obtain ⟨v,hv,fix⟩ := P.discounted.fixed
  choose k hk using fun j => in_cell (m := P.mesh) (v j) (hv j)
  have lower : rexp ((n:ℝ)*gain)*(1/(P.mesh:ℝ))^(Fintype.card J) ≤ score p k := by
    induction hist with
    | start => simp [score,uniform]
    | step _ b bad ih =>
      have h := b.increase k (b.progress hv fix P.tau.1 P.size k hk bad)
      rw [Nat.cast_succ,add_mul,one_mul,add_comm,Real.exp_add,mul_assoc]
      exact (mul_le_mul_of_nonneg_left ih (Real.exp_pos gain).le).trans h
  by_contra! h
  have b : (limit (Fintype.card J) P.mesh:ℝ) ≤ n := by exact_mod_cast h
  exact (exhausted (Fintype.card J) P.mesh).not_ge ((mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right b (by linarith [gain_bound] : 0 ≤ gain)))
    (by positivity)).trans (lower.trans (score_le p k)))

variable (L : Simplex.Solver) (a : Evaluator P)

/-- A padded d+1 element array for thresholding, normalization, clipping,
the two extrema scans per axis, the residual minimum and its test. -/
def post (d : ℕ) := 16 + 4*(d+1) + 2*d*(d+1) + 4*d*(d+1) + (d+1)

theorem post_bound {p : J → Law (Fin P.mesh)} {t u : ℕ} (h : t ≤ u)
    (s : Bands.Memory P p t) (z : Pass a p t) :
    let d := Fintype.card J
    z.ops + post d + (Counting.refresh s z.b).ops ≤
      P.loopCost u + z.q*Cost.point d u P.depth := by
  intro d
  have l : Cost.point d t P.depth ≤ Cost.point d u P.depth := by
    unfold Cost.point Cost.rank
    gcongr
  have k := z.ops_bound.trans (Nat.add_le_add_left (Nat.mul_le_mul_left z.q l) _)
  have f := Counting.refresh_ops s z.b
  have b : post d + (Counting.refresh s z.b).ops ≤ Cost.finish d u P.levels := by
    refine (Nat.add_le_add_left f _).trans ?_
    change post d + d * _ ≤ _
    have g : Cost.rank t ≤ Cost.rank u := by unfold Cost.rank;gcongr
    refine (Nat.add_le_add_left (Nat.mul_le_mul_left d
      (Nat.add_le_add_right (Nat.mul_le_mul_left 4 g) _)) _).trans ?_
    unfold Cost.finish post
    have hd : 0 < d := Fintype.card_pos
    nlinarith [Nat.zero_le (d*d)]
  unfold Input.loopCost
  dsimp only [d] at *
  omega

structure Output (p : J → Law (Fin P.mesh)) (t : ℕ) where
  n : ℕ
  x : J → ℝ
  queries : ℕ
  programs : ℕ
  ops : ℕ
  bill : Receipt (Fintype.card J) queries programs ops
  ops_bound : ∀ u, t+n ≤ u → ops ≤ n * P.loopCost u +
    queries * Cost.point (Fintype.card J) u P.depth
  trace : a.Counted p n x queries
  lp : programs ≤ n * P.innerLimit + queries

def loop : (fuel t : ℕ) → (p : J → Law (Fin P.mesh)) →
    Bands.Memory P p t → History P.discounted P.τ₀ t p →
    t+fuel = limit (Fintype.card J) P.mesh → Output a p t
  | 0, _, _, _, hist, time => False.elim ((still_time hist).ne (by simpa using time))
  | fuel+1, t, p, s, hist, time => by
    let z := pass L a s
    let b := z.b
    let i := minimum b.c.μ b.est
    by_cases bad : 3*P.τ₀/4 < b.est i.val
    · have fail : b.fail := fun j => bad.trans_le (i.property j)
      let r := loop fuel (t+1) b.update (Counting.updated s b) (.step hist b fail) (by omega)
      refine ⟨r.n+1,r.x,z.q+r.queries,z.lp+r.programs,
        z.ops + post (Fintype.card J) + (Counting.refresh s b).ops + r.ops,
        refreshed z.bill _ _ r.bill,?_,
        .next b z.charge fail r.trace,?_⟩
      · intro u hu
        have left := post_bound a (show t ≤ u by omega) s z
        have right := r.ops_bound u (by omega)
        refine (Nat.add_le_add left right).trans_eq ?_
        ring
      · rw [Nat.succ_mul]
        have := z.count
        have := r.lp
        omega
    · let m := bits (Fintype.card J) (P.τ₀/4)
      let x := z.tested i.val
      have ex : x = roundTo m (b.x i.val) := z.grid _
      have hx := phys_cube p (b.spec.cube i.val)
      have ok := round_spec m hx
      have near : dist₁ (roundTo m (b.x i.val)) (b.x i.val) ≤ P.τ₀/16 :=
        ok.2.2.trans ((bits_ok (J := J) (div_pos P.tau.1 (by norm_num : (0:ℝ) < 4))).trans_eq
          (by ring))
      refine ⟨1,x,z.q,z.lp,z.ops + post (Fintype.card J),accepted z.bill _,?_,
        .done b z.charge i.val (le_of_not_gt bad) (ex.symm ▸ ok.1) (ex.symm ▸ ok.2.1)
          (by rw [ex]; exact near),by simpa using z.count⟩
      intro u hu
      rw [one_mul]
      exact (Nat.le_add_right _ _).trans (post_bound a (show t ≤ u by omega) s z)

def solve := loop L a (limit (Fintype.card J) P.mesh) 0
  (fun _ => uniform P.mesh) (.start P) .start (Nat.zero_add _)

theorem solve_spec :
    let r := solve L a
    a.Counted (fun _ => uniform P.mesh) r.n r.x r.queries ∧
    r.n ≤ limit (Fintype.card J) P.mesh ∧ Dyadic r.x ∧ InCube r.x ∧
    dist₁ (P.F r.x) r.x ≤ P.ε ∧
    (r.queries:ℝ) ≤ P.base.x^69 ∧ (r.programs:ℝ) ≤ P.base.x^70 := by
  intro r
  obtain ⟨hn,dy,hx,hr,hq,hb⟩ := a.counted_sound r.trace
  have h : r.programs ≤ P.programs :=
    r.lp.trans (Nat.add_le_add (Nat.mul_le_mul_right _ hn) hq)
  exact ⟨r.trace,hn,dy,hx,hr,hb,(Nat.cast_le.mpr h).trans P.program_size.upper⟩

/-- With exact evaluation of F and any fixed LP oracle the output and both
counters are functions of the input. -/
theorem endpoint (P : Input J) :
    let r := solve L P.exactEvaluator
    InCube r.x ∧ dp 1 (P.F r.x) r.x ≤ P.ε ∧
    (r.queries:ℝ) ≤ (65536 + Fintype.card J + log (1/P.ε))^69 ∧
    (r.programs:ℝ) ≤ (65536 + Fintype.card J + log (1/P.ε))^70 := by
  obtain ⟨_,_,_,hx,hr,hq,hp⟩ := solve_spec L P.exactEvaluator
  exact ⟨hx,by rw [dp_one]; exact hr,hq,hp⟩

end Machine
end FixedPoint.One
