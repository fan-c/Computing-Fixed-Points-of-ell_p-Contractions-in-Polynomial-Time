import Machine.OnlineDrive

/-! Online correctness for returned answers. A stopped run is a
separate outcome. The sizing exponent is an explicit parameter. -/
namespace FixedPoint.Online
variable {S : Type} {o : Service S} {x : Input} [NeZero x.d]

theorem signedOnline (P : One.Input (Fin x.d)) (hp : x.p = 1) (he : (x.eps:ℝ) = P.ε)
    (h : Honest x.d P.F o) (k : ℕ) (b : S) :
    let N := ceiling x k
    let z := run x k o b
    Costs N N x z.1 ∧ z.2 ≠ .fuel ∧
      ∀ y, z.2 = .answer y → y.length = x.d ∧ InCube (Check.vector x.d y) ∧
        One.dist₁ (P.F (Check.vector x.d y)) (Check.vector x.d y) ≤ P.ε := by
  obtain ⟨g,⟨v,t⟩,c⟩ := running (x:=x) h k b
  refine ⟨c,v,fun y e => ?_⟩
  have a := answered (t y e)
  rw [audit,if_pos hp,List.any_eq_true] at a
  obtain ⟨r,hr,s⟩ := a
  have l := ((play_session (sized x k) g).1 r hr).1
  have s' := s
  simp only [Check.one,Bool.and_eq_true] at s'
  exact ⟨(Check.checked s'.1.1).1,Check.signed_sound P he l s⟩

theorem finiteOnline (P : Problem (Fin x.d)) (hp : (x.p:ℝ) = P.p) (he : (x.eps:ℝ) = P.ε)
    (h : Honest x.d P.F₀ o) (k : ℕ) (b : S) :
    let N := ceiling x k
    let z := run x k o b
    Costs N N x z.1 ∧ z.2 ≠ .fuel ∧
      ∀ y, z.2 = .answer y → y.length = x.d ∧ InCube (Check.vector x.d y) ∧
        dp P.p (P.F₀ (Check.vector x.d y)) (Check.vector x.d y) ≤ P.ε := by
  have gt : x.p ≠ 1 := by
    intro e
    rw [e,Rat.cast_one] at hp
    exact (ne_of_lt P.hp) hp
  obtain ⟨g,⟨v,t⟩,c⟩ := running (x:=x) h k b
  refine ⟨c,v,fun y e => ?_⟩
  have a := answered (t y e)
  rw [audit,if_neg gt,List.any_eq_true] at a
  obtain ⟨r,hr,s⟩ := a
  have l := ((play_session (sized x k) g).1 r hr).1
  have s' := s
  simp only [Check.many,Bool.and_eq_true] at s'
  exact ⟨(Check.checked s'.1.1).1,Check.finite_sound P hp he l s⟩

end FixedPoint.Online
