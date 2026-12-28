import Machine.BitSignedSize

noncomputable section
open Finset
namespace FixedPoint.Bits.Game
open RatGame

structure Sheet (p : Profile) (D C : ℝ) (w : ℕ) : Prop where
  whole : Whole D
  pos : 0 < D
  knots : ∀ x ∈ p.marks, On D x
  unit : ∀ x ∈ p.marks, x ∈ Set.Icc (0:ℝ) 1
  base : Whole C
  cp : 0 < C
  scale : C ≤ 2^w
  weights : ∀ x, On C (p.f x)
  active : ∀ x, 0 < C*p.f x
  bound : ∀ x, C*p.f x ≤ 2^w

variable {J : Type} {b : State J} {j : J} {p : Profile}
  {D C : ℝ} {w : ℕ}

theorem first : Sheet Profile.initial 1 1 0 := by
  refine ⟨int1,zero_lt_one,?_,?_,int1,zero_lt_one,by simp,?_,?_,?_⟩ <;>
    simp [Profile.initial,int1.on int1]

def massKeys (p : Profile) (C : ℝ) := ∏ k ∈ range p.n, C*p.weight k

namespace Sheet
variable (g : Sheet p D C w)
include g

theorem edge (k : ℕ) : On D (p.edge k) := by
  unfold Profile.edge
  split
  · rename_i e
    let i : Fin p.keys.card := ⟨k,e⟩
    have t : p.node i ∈ p.keys := (p.keys.orderIsoOfFin rfl i).property
    simp only [Profile.keys,mem_insert,mem_filter] at t
    change On D (p.node i)
    rcases t with t|t|t
    · rw [t];exact int0.on g.whole
    · rw [t];exact int1.on g.whole
    · exact g.knots _ t.1
  · exact int1.on g.whole

theorem primitive {x : ℝ} (h : On D x) : On (C*D) (p.primitive x) := by
  apply On.each
  intro k _
  have a := g.edge k
  have f := g.edge (k+1)
  apply On.mul (g.weights _)
  simp only [Profile.clamp,min_def,max_def]
  split_ifs <;> assumption

theorem product : Whole (massKeys p C) ∧ 0 < massKeys p C ∧ massKeys p C ≤ 2^(w*p.n) := by
  refine ⟨Whole.prod _ _ fun i _ => g.weights _,prod_pos fun i _ => g.active _,?_⟩
  have h : massKeys p C ≤ ∏ _i ∈ range p.n, (2:ℝ)^w :=
    prod_le_prod (fun i _ => (g.active _).le) (fun i _ => g.bound _)
  rwa [prod_const,card_range,← pow_mul] at h

/-- One product of the integer heights clears *all* quantiles with
denominator U. The incoming position denominator D occurs just once. -/
theorem inverse (m : p.Models b j) {U x : ℝ} (u : Whole U)
    (hx : x ∈ Set.Icc (0:ℝ) 1) (z : On U (b.cdf j x)) :
    On (D*U*massKeys p C) x := by
  by_cases endpt : x = 1
  · subst x;exact int1.on ((g.whole.mul u).mul g.product.1)
  have h : x < 1 := lt_of_le_of_ne hx.2 endpt
  obtain ⟨i,hi,l,r⟩ := first_crossing (n:=p.n) (fun k => p.edge k ≤ x)
    (by dsimp only;rw [p.first_edge];exact hx.1) (by dsimp only;rw [p.last_edge];exact h.not_ge)
  have he := p.interval hi
  have diff := p.increment he.1 hx.2 l (d:=p.weight i)
    (fun _ v e => (p.constant_on hi v (e.trans_le (le_of_not_ge r))).symm)
  obtain ⟨a,_,ha⟩ := m.mass
  have ex := ha x
  rw [min_eq_left hx.2,min_eq_right hx.1] at ex
  have total : On (C*D) a := by
    have e := ha 1
    rw [min_self,min_eq_right zero_le_one,(Profile.ends_cdf b j).2,mul_one] at e
    rw [← e];exact (g.primitive (int1.on g.whole)).sub (g.primitive (int0.on g.whole))
  have eq : D*U*(C*p.weight i)*x =
      (C*D*a)*(U*b.cdf j x) +
      U*(C*D*(p.primitive 0-p.primitive (p.edge i))) +
      U*(C*p.weight i)*(D*p.edge i) := by
    linear_combination C*D*U * ex - C*D*U * diff
  apply On.total (fun k => C*p.weight k) (fun _ => g.weights _) (mem_range.mpr hi)
  unfold On;rw [eq]
  exact ((Whole.mul total z).add (u.mul ((g.primitive (int0.on g.whole)).sub
    (g.primitive (g.edge i))))).add ((u.mul (g.weights _)).mul (g.edge i))

end Sheet
end FixedPoint.Bits.Game
