import Legacy.GameTrace

/-! Auxiliary registers shared across all rounds. All inputs beyond the
dimension, p and ε are outputs of Initialize.finite or Endpoint.signed.
The radius and tolerance enter both the cut fuel and the actual search. -/
noncomputable section
namespace FixedPoint.Shared
open Scalar Initialize EAH
local infixl:65 " +ₛ " => Scalar.add
local infixl:65 " -ₛ " => Scalar.sub
local infixl:70 " *ₛ " => Scalar.mul
local infixl:70 " /ₛ " => Scalar.div

variable {J : Type} [Fintype J] [Nonempty J] [DecidableEq J]

def game (d ne nf nc a b : ℕ) (p ε γ B K ζ : ℝ) :=
  (nat d *ₛ nat ne).bind fun t =>
  (reg 1 /ₛ (reg 12 *ₛ nat d *ₛ reg t)).bind fun margin =>
  (reg 2 *ₛ powerR (reg B /ₛ reg K) (reg p -ₛ reg 1)).bind fun beta =>
  (reg 1 -ₛ reg γ).bind fun factor =>
  (reg ε /ₛ reg 2).bind fun threshold =>
  (radiusAt nf).bind fun rf =>
  (toleranceAt nf ζ).bind fun tf =>
  (radiusAt nc).bind fun rc =>
  (toleranceAt nc ζ).bind fun tc =>
  (⟨max nf nc,1⟩ : Scalar ℕ).bind fun n =>
  (⟨max a b,1⟩ : Scalar ℕ).bind fun m =>
  (reg 3 *ₛ nat n +ₛ nat m +ₛ reg 1).bind fun col =>
  (reg 5 *ₛ nat n +ₛ reg 2 *ₛ nat m +ₛ reg 2).bind fun row =>
  reg [t,margin,beta,factor,threshold,rf,tf,rc,tc,col,row]

def games (P : Problem J) :=
  game (Fintype.card J) P.ne P.nf P.outerDim P.Nf P.Nc P.p P.ε P.γ P.B P.K P.ζ

theorem game_eq {P : Problem J} {b : State J} {n : ℕ} (s : Store P b n) :
    let g := s.plan.r.grid
    (games P).val = [g.T,g.margin,g.β,1-P.γ,P.ε/2,radius P.nf,tolerance P.nf P.ζ,
      radius P.outerDim,tolerance P.outerDim P.ζ,P.cols,P.rows] := by
  change _ = [_,_,_,_,_,_,_,_,_,(↑(3*max P.nf P.outerDim + max P.Nf P.Nc+1):ℝ),
    (↑(5*max P.nf P.outerDim+2*max P.Nf P.Nc+2):ℝ)]
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat]
  rfl

omit [Nonempty J] [DecidableEq J] in
theorem game_cost (P : Problem J) : (games P).ops ≤ 40 := by
  change 27 ≤ 40
  decide

def signed (d : ℕ) (γ τ : ℝ) :=
  (reg 1 -ₛ reg γ).bind fun factor =>
  (reg τ /ₛ reg 4).bind fun tol =>
  (reg 3 *ₛ reg τ /ₛ reg 4).bind fun threshold =>
  (reg 2 *ₛ nat d *ₛ (nat d +ₛ reg 1)).bind fun c =>
  (reg 2 *ₛ reg c +ₛ nat d +ₛ reg 2).bind fun r =>
  (((reg 1).exp).sub (reg 1)).bind fun u =>
  reg [factor,tol,threshold,c,r,u]

omit [Nonempty J] [DecidableEq J] in
theorem signed_eq (P : One.Input J) :
    (signed (Fintype.card J) P.γ P.τ₀).val =
      [1-P.γ,P.τ₀/4,3*P.τ₀/4,P.columns,P.rows,One.boost] := by
  unfold One.Input.rows One.Input.columns One.poolLimit Simplex.rows
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat]
  rfl

theorem signed_cost (d : ℕ) (γ τ : ℝ) : (signed d γ τ).ops = 12 := rfl

def active {E : Type} [Fintype E] (a : J → E → ℝ) :=
  table fun j => table fun e => (⟨decide (0 < a j e),1⟩ : Scalar Bool)

omit [DecidableEq J] [Nonempty J] in
theorem active_eq {P : Problem J} {b : State J} (s : Stage P b) :
    (∀ j e, (active s.r.grid.α).val j e = true ↔ 0 < s.r.grid.α j e) ∧
    (active s.r.grid.α).ops ≤ 8*P.axes^5 := by
  constructor
  · simp [active,table]
  · simp only [active,table,Finset.sum_const,Finset.card_univ,smul_eq_mul,
      mul_one,Fintype.card_fin,s.fine]
    have h : P.axes^1 ≤ P.axes^5 := pow_le_pow_right₀ P.extents.1 (by decide)
    rw [pow_one] at h
    have := P.extents.2.2.2.1
    omega

end FixedPoint.Shared
