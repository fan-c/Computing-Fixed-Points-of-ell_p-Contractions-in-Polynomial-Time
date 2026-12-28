import Machine.OnlineReceipt

namespace FixedPoint.Online.Check
open One.Paper RatGame
variable {d : ℕ} [NeZero d] {x : List ℚ} {r : Exchange} {e p : ℚ} {c : Bool}

theorem signed_sound (P : One.Input (Fin d)) (he : (e:ℝ) = P.ε)
    (h : Legit P.F r) (a : one d e c x r) :
    InCube (vector d x) ∧ One.dist₁ (P.F (vector d x)) (vector d x) ≤ P.ε := by
  simp only [one,Bool.and_eq_true] at a
  obtain ⟨⟨u,t⟩,g⟩ := a
  have l := (checked u).2
  rw [oneB_eq P he] at t
  have b : vector d r.2 = (device P c).O (vector d x) := response h u t
  have y (j : Fin d) : (part r.2 j:ℝ) = (device P c).O (vector d x) j := congrFun b j
  refine ⟨l,accept (device P c).feed l ?_⟩
  unfold signedTest at g
  have z := (Rat.cast_le (K:=ℝ)).mpr (of_decide_eq_true g)
  push_cast at z
  rw [oneB_eq P he,he] at z
  simp_rw [y] at z
  change (∑ j : Fin d, |(1-γ P)*(device P c).O (vector d x) j-vector d x j|) ≤
    P.ε/2 + 2*((plan P).d*(1/2:ℝ)^(plan P).bits)
  simp only [γ,Fintype.card_fin,show (plan P).d = d by simp [plan],← mul_assoc]
  exact z

theorem score_cast (p z : ℚ) (m : ℕ) :
    (score p m z:ℝ) = (z:ℝ)*RatGame.pw ((p:ℝ)-1) m z := by
  simp [score,pw_cast]

theorem factor_cast (p : ℚ) :
    (factor p:ℝ) = if (p:ℝ)-1 = (⌊(p:ℝ)-1⌋₊:ℝ) then 1 else 3/4 := by
  have t (i : ℕ) : (p:ℝ)-1 = (i:ℝ) ↔ p-1 = (i:ℚ) := by norm_cast
  simp only [factor,down_cast,Rat.cast_sub,Rat.cast_one,t]
  split <;> norm_num

theorem finite_sound (P : Problem (Fin d)) (hp : (p:ℝ) = P.p) (he : (e:ℝ) = P.ε)
    (h : Legit P.F₀ r) (a : many d p e c x r) :
    InCube (vector d x) ∧ dp P.p (P.F₀ (vector d x)) (vector d x) ≤ P.ε := by
  simp only [many,Bool.and_eq_true] at a
  obtain ⟨⟨u,t⟩,g⟩ := a
  have l := (checked u).2
  let U := rounded P c
  have z := many_eq U hp he
  rw [z.1] at t
  have b : vector d r.2 = U.O (vector d x) := response h u t
  have y (j : Fin d) : (part r.2 j:ℝ) = U.O (vector d x) j := congrFun b j
  refine ⟨l,U.success l ?_⟩
  unfold finiteTest at g
  have v := (Rat.cast_le (K:=ℝ)).mpr (of_decide_eq_true g)
  simp only [Rat.cast_sum,score_cast,Rat.cast_mul,factor_cast,z.2] at v
  push_cast at v
  have hpu : (p:ℝ) = U.p := hp
  have heu : (e:ℝ) = U.ε := he
  simp_rw [y,heu,hpu] at v
  simp only [Data.test,Data.score,Data.power,Data.residual,Data.H,Problem.γ,Fintype.card_fin]
  exact v

end FixedPoint.Online.Check
