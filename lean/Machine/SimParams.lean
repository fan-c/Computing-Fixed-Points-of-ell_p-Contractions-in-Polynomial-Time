import Machine.SimSeed

namespace FixedPoint.Online.Proof.Init
open One.Paper Check

namespace Params
variable (x : Input)
def g := x.eps/(4*x.d)
def delta := g x * x.eps/16
def lambdaGoal := 2*x.d/delta x
def L := lg (lambdaGoal x)
def h := 1/(16384*(x.d:ℚ)*x.d*L x*L x)
def stages := 2*x.d*(L x:ℚ)/h x
def ratio := 1-h x/(2*x.d)
def q := 1+1/(64*(x.d:ℚ)*L x)
def cutoff := delta x/(4*((x.d:ℚ)+1)*(x.d+stages x*h x))
def rad := x.d/delta x
def epochs := 3*x.d*lg (rad x)+1
def target (n : ℕ) := max (16*(x.d:ℚ)/(h x*ratio x^n)) (16*(x.d:ℚ)/delta x)

variable [NeZero x.d] (P : One.Input (Fin x.d))
structure Correct : Prop where
  gamma : (g x:ℝ) = γ P
  l : L x = (plan P).Λ
  spacing : (h x:ℝ) = (plan P).h
  count : stages x = (plan P).K
  factor : (ratio x:ℝ) = 1-(plan P).h/(2*(plan P).d)
  costs : (q x:ℝ) = (plan P).q
  price : (cutoff x:ℝ) = (plan P).ζ
  time : epochs x = rounds P
  digits : lg (target x (plan P).K) = (plan P).bits
  radius : lg (rad x) ≤ L x

theorem correct (he : (x.eps:ℝ) = P.ε) : Correct x P := by
  have dim : (x.d:ℝ) = (plan P).d := by simp [plan]
  have dg : (g x:ℝ) = γ P := by simp [g,γ,he]
  have dd : (delta x:ℝ) = (plan P).δ := by
    rw [delta,Rat.cast_div,Rat.cast_mul,dg,he]
    norm_num [plan,One.Input.τ₀];ring
  have goal : (lambdaGoal x:ℝ) = 2*(plan P).d/(plan P).δ := by
    rw [lambdaGoal,Rat.cast_div,dd];push_cast;rw [dim]
  have pos := (plan P).pos
  have dp := (plan P).dp
  have ll : L x = (plan P).Λ := by
    rw [L,lg_cast (by rw [goal];positivity),goal];rfl
  have hh : (h x:ℝ) = (plan P).h := by
    unfold h;push_cast;rw [dim,ll,Plan.h];ring
  have ss : stages x = (plan P).K := by
    apply Rat.cast_injective (α:=ℝ)
    rw [stages,Rat.cast_div,hh];push_cast;rw [dim,ll]
    exact (div_eq_iff (plan P).step.1.ne').mpr (plan P).exact_ticks.symm
  have ff : (ratio x:ℝ) = 1-(plan P).h/(2*(plan P).d) := by
    rw [ratio,Rat.cast_sub,Rat.cast_div,hh];push_cast;rw [dim]
  have rr : (rad x:ℝ) = (plan P).d/(plan P).δ := by
    rw [rad,Rat.cast_div,dd,Rat.cast_natCast,dim]
  have gg : (target x (plan P).K:ℝ) = (plan P).required := by
    unfold target
    rw [Rat.cast_max,Rat.cast_div,Rat.cast_div,Rat.cast_mul,Rat.cast_mul,
      Rat.cast_pow,hh,ff,dd,Plan.required,Plan.time,sub_sub_cancel]
    push_cast;rw [dim]
  refine ⟨dg,ll,hh,ss,ff,?_,?_,?_,?_,?_⟩
  · unfold q;push_cast;rw [dim,ll,Plan.q,Plan.β];ring
  · unfold cutoff
    rw [Rat.cast_div,dd,Rat.cast_mul,Rat.cast_add,Rat.cast_mul (stages x) _,hh,ss]
    push_cast;rw [dim];rfl
  · have r : (rad x:ℝ) = 1/ρ P := by
      rw [rr,ρ,Fintype.card_fin,dim,one_div,inv_div]
    rw [epochs,lg_cast (by rw [rr];positivity),r,rounds,Fintype.card_fin]
  · rw [lg_cast (by rw [gg];exact (plan P).req),gg];rfl
  · apply (lg_iff _).mpr
    apply le_trans _ ((lg_iff _).mp (show lg (lambdaGoal x) ≤ L x from le_rfl))
    rw [← Rat.cast_le (K:=ℝ),rr,goal]
    exact div_le_div_of_nonneg_right (by linarith) pos.le

end Params
end FixedPoint.Online.Proof.Init
