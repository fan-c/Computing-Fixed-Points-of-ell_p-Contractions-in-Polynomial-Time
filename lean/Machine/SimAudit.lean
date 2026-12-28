import Machine.SimMap

namespace FixedPoint.Online.Proof
open Check One.Paper RatGame
variable {S : Type} {x : Online.Input} [NeZero x.d]
  {a : Point S} {y : List ℚ} {q : Exchange}

theorem signed_audit (P : One.Input (Fin x.d)) (hp : x.p = 1) (he : (x.eps:ℝ) = P.ε)
    (len : y.length = x.d) (hy : InCube (vector x.d y)) (mem : q ∈ a.past)
    (law : Legit P.F q) (t : matchesAt (plan P).bits x.d x.snap y q)
    (passed : let u := vector x.d y
              let f := (device P x.snap).feed
              One.dist₁ (f.Y u) u ≤ P.τ₀ + 2*f.e) :
    audit x a.past y := by
  have l := inside_of len hy
  have b : vector x.d q.2 = (device P x.snap).O (vector x.d y) := response law l t
  have reply (j : Fin x.d) : (part q.2 j:ℝ) = (device P x.snap).O (vector x.d y) j := congrFun b j
  rw [audit,if_pos hp,List.any_eq_true]
  refine ⟨q,mem,?_⟩
  simp only [one,l,Bool.and_eq_true,oneB_eq P he,t,true_and,signedTest,decide_eq_true_eq]
  apply (Rat.cast_le (K:=ℝ)).mp
  push_cast
  rw [he]
  simp_rw [reply]
  change (∑ j : Fin x.d, |(1-γ P)*(device P x.snap).O (vector x.d y) j-vector x.d y j|) ≤
    P.ε/2 + 2*((plan P).d*(1/2:ℝ)^(plan P).bits) at passed
  simp only [γ,Fintype.card_fin,show (plan P).d = x.d by simp [plan],← mul_assoc] at passed
  exact passed

theorem finite_audit (P : Problem (Fin x.d)) (hp : (x.p:ℝ) = P.p) (he : (x.eps:ℝ) = P.ε)
    (len : y.length = x.d) (hy : InCube (vector x.d y)) (mem : q ∈ a.past)
    (law : Legit P.F₀ q) (t : matchesAt (rounded P x.snap).bits x.d x.snap y q)
    (passed : (rounded P x.snap).test (vector x.d y)) :
    audit x a.past y := by
  have gt : x.p ≠ 1 := by
    intro e
    rw [e,Rat.cast_one] at hp
    exact (ne_of_lt P.hp) hp
  let U := rounded P x.snap
  change matchesAt U.bits x.d x.snap y q = true at t
  have z := many_eq U hp he
  have l := inside_of len hy
  have b : vector x.d q.2 = U.O (vector x.d y) := response law l t
  have reply (j : Fin x.d) : (part q.2 j:ℝ) = U.O (vector x.d y) j := congrFun b j
  rw [audit,if_neg gt,List.any_eq_true]
  refine ⟨q,mem,?_⟩
  simp only [many,l,Bool.and_eq_true,z.1,t,true_and,finiteTest,decide_eq_true_eq]
  apply (Rat.cast_le (K:=ℝ)).mp
  simp only [Rat.cast_sum,score_cast,Rat.cast_mul,factor_cast,z.2]
  push_cast
  have hpu : (x.p:ℝ) = U.p := hp
  have heu : (x.eps:ℝ) = U.ε := he
  simp_rw [reply,heu,hpu]
  change U.test (vector x.d y) at passed
  simp only [Data.test,Data.score,Data.power,Data.residual,Data.H,Problem.γ,Fintype.card_fin] at passed
  exact passed

end FixedPoint.Online.Proof
