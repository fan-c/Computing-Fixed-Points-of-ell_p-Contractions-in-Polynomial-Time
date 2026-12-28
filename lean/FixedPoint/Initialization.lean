import FixedPoint.PassArithmetic

/-! Straight-line initialization over exact real and natural registers.
The ceiling and floor instructions are implemented by comparison scans.
Only the dimension and the scalar input parameters are inputs. -/
noncomputable section
namespace FixedPoint.Initialize
open Real Scalar EAH
local infixl:65 " +ₛ " => Scalar.add
local infixl:65 " -ₛ " => Scalar.sub
local infixl:70 " *ₛ " => Scalar.mul
local infixl:70 " /ₛ " => Scalar.div

def ln (x : Scalar ℝ) : Scalar ℝ := ⟨log x.val,x.ops+1⟩
def lg (x : Scalar ℝ) := ln x /ₛ ln (reg 2)
def sqrtR (x : Scalar ℝ) : Scalar ℝ := ⟨√x.val,x.ops+1⟩
def powerR (x y : Scalar ℝ) : Scalar ℝ := ⟨x.val^y.val,x.ops+y.ops+1⟩
def powNat (x : Scalar ℝ) (n : ℕ) : Scalar ℝ := ⟨x.val^n,x.ops+1⟩
def lower (x y : Scalar ℝ) : Scalar ℝ := ⟨min x.val y.val,x.ops+y.ops+1⟩
def up (x : Scalar ℝ) : Scalar ℕ := ⟨⌈x.val⌉₊,x.ops+(Scalar.ceiling x.val).ops⟩
def down (x : Scalar ℝ) : Scalar ℕ := ⟨⌊x.val⌋₊,x.ops+(Scalar.floor x.val).ops⟩
def inc (x : Scalar ℕ) : Scalar ℕ := ⟨x.val+1,x.ops+1⟩
def nat (n : ℕ) := reg (n:ℝ)

theorem up_eq (x : Scalar ℝ) : up x = x.bind Scalar.ceiling := by
  simp [up,Scalar.bind,Scalar.ceiling_eq]

theorem down_eq (x : Scalar ℝ) : down x = x.bind Scalar.floor := by
  simp [down,Scalar.bind,Scalar.floor_eq]

theorem pow_eq (x : Scalar ℝ) (k : ℕ) : powNat x k = powerR x (nat k) := by
  simp [powNat,powerR,nat,reg]

def meshPower (k : ℕ) : Scalar ℕ := ⟨2^k,1⟩
theorem meshPower_eq (k : ℕ) : ((meshPower k).val:ℝ) = (powerR (reg 2) (nat k)).val := by
  simp [meshPower,powerR,nat,reg]

def radiusAt (n : ℕ) := reg 3 *ₛ sqrtR (nat n)
def toleranceAt (n : ℕ) (ζ : ℝ) := reg ζ /ₛ (reg 4 *ₛ nat n)
def cuts (n : ℕ) (ζ : ℝ) :=
  inc (up (reg 2 *ₛ nat n *ₛ (nat n +ₛ reg 1) *ₛ ln (radiusAt n /ₛ toleranceAt n ζ)))

def dims (d S nc : ℕ) : Scalar (ℕ × ℕ) :=
  ⟨(d*(2*S+1),2*d*(d*nc*(2*S+1))),8⟩

def finite (d : ℕ) (p ε : ℝ) :=
  (reg ε /ₛ (reg 8 *ₛ nat d)).bind fun γ =>
  (reg γ *ₛ reg ε /ₛ (reg 1024 *ₛ nat d)).bind fun ρ =>
  (reg γ *ₛ powerR (reg ε /ₛ reg 8) (reg p) /ₛ reg 16).bind fun M =>
  (reg M /ₛ (reg 256 *ₛ nat d)).bind fun ζ =>
  (up (reg 4 *ₛ reg p)).bind fun B =>
  (up (lg (reg 1 /ₛ reg ζ))).bind fun S =>
  (up (lg (nat B) +ₛ lg (reg 1 /ₛ reg ζ) /ₛ (reg p -ₛ reg 1))).bind fun H =>
  (reg 256 *ₛ powNat (nat d) 3 *ₛ nat H *ₛ nat B *ₛ nat S).bind fun L =>
  (up (powerR (reg 16 *ₛ powNat (reg L) 2) (reg 1 /ₛ (reg p -ₛ reg 1)))).bind fun f =>
  (nat B *ₛ nat f).bind fun K =>
  (reg L *ₛ reg K).bind fun N =>
  (down (reg 5 *ₛ nat H *ₛ nat B *ₛ reg K)).bind fun nc =>
  (down (reg 8 *ₛ nat H *ₛ nat B *ₛ reg N)).bind fun ne =>
  (up (lg (reg 1 /ₛ (reg ζ /ₛ nat d /ₛ (nat S *ₛ (nat S +ₛ reg 1) +ₛ reg 1))))).bind fun b =>
  (inc (down (nat d *ₛ ln (reg 1 /ₛ reg ρ) /ₛ
    (ln (reg 3 /ₛ reg 2) -ₛ (reg 3 /ₛ reg 8))))).bind fun t =>
  (⟨d*2,1⟩ : Scalar ℕ).bind fun h =>
  (inc (down (reg 12 *ₛ nat h *ₛ powNat (nat d *ₛ nat ne) 2))).bind fun s =>
  (dims d S nc).bind fun dim =>
  (cuts dim.1 ζ).bind fun nf =>
  (cuts dim.2 ζ).bind fun no =>
    reg ([γ,ρ,M,ζ,(B:ℝ),L,K,N],[S,H,f,nc,ne,b,t,s,dim.1,dim.2,nf,no])

namespace Endpoint
open One

def signed (d : ℕ) (ε : ℝ) :=
  (reg ε /ₛ (reg 8 *ₛ nat d)).bind fun γ =>
  (reg ε /ₛ reg 2).bind fun τ =>
  (reg γ *ₛ reg τ /ₛ reg 32).bind fun δ =>
  (up (lg (reg 1 /ₛ (reg γ *ₛ reg τ /ₛ (reg 32 *ₛ nat d))))).bind fun k =>
  (meshPower k).bind fun m =>
  (reg γ /ₛ (reg 2 *ₛ nat m)).bind fun g =>
  (reg 16 *ₛ nat d *ₛ (reg 1 +ₛ ln (reg 1 /ₛ reg g))).bind fun D =>
  (reg 1 /ₛ (reg 32 *ₛ reg D)).bind fun β =>
  (reg δ /ₛ (reg 8 *ₛ (nat d +ₛ reg D) *ₛ (nat d +ₛ reg 1))).bind fun α =>
  (reg 1 +ₛ ln (reg 1 /ₛ reg α)).bind fun L =>
  (up (lg (reg 1 /ₛ (reg β /ₛ (reg 64 *ₛ nat d *ₛ reg L))))).bind fun q =>
  (powNat (reg 1 /ₛ reg 2) q).bind fun h =>
  (lower (reg g *ₛ reg h /ₛ reg 8) (reg δ /ₛ reg 8)).bind fun η =>
  (up (lg (reg 1 /ₛ (reg η /ₛ (reg 4 *ₛ nat d))))).bind fun b =>
  (up (lg (reg 1 /ₛ ((reg τ /ₛ reg 4) /ₛ (reg 4 *ₛ nat d))))).bind fun a =>
  (down (reg D /ₛ reg h)).bind fun n =>
  (inc (down (nat d *ₛ ln (nat m) /ₛ (ln (reg 2) /ₛ reg 2)))).bind fun t =>
    reg ([γ,τ,δ,g,D,β,α,h,η],[m,q,b,a,n,t])

end Endpoint

variable {J : Type} [Fintype J] [Nonempty J]

omit [Nonempty J] in
set_option maxRecDepth 6000 in
theorem finite_eq (P : Problem J) :
    (finite (Fintype.card J) P.p P.ε).val =
      ([P.γ,P.ρ,P.M,P.ζ,P.B,P.L,P.K,P.N],
       [P.S,P.H,P.factor,P.nc,P.ne,P.bisections,P.budget,P.spins,P.nf,P.outerDim,P.Nf,P.Nc]) := by
  unfold Problem.spins Hyp
  rw [Fintype.card_prod,Fintype.card_bool]
  rfl

set_option maxRecDepth 6000 in
theorem signed_eq (P : One.Input J) :
    let d := Fintype.card J
    (Endpoint.signed d P.ε).val =
      ([P.γ,P.τ₀,P.δ,P.gap,P.cfg.D,P.cfg.β,P.cfg.α,P.cfg.h,P.precision],
       [P.mesh,P.shiftLevel,One.bits d P.precision,One.bits d (P.τ₀/4),P.innerLimit,
        One.limit d P.mesh]) := by
  rfl

omit [Nonempty J] in
set_option maxRecDepth 6000 in
set_option maxHeartbeats 1000000 in
theorem finite_ops (P : Problem J) :
    (finite (Fintype.card J) P.p P.ε).ops = 98 + P.initScans := by
  unfold Problem.initScans Hyp
  rw [Fintype.card_prod,Fintype.card_bool]
  simp only [finite,Scalar.bind,reg,Scalar.mul,Scalar.div,Scalar.add,Scalar.sub,up,down,nat,
    ln,lg,powerR,powNat,inc,dims,cuts,radiusAt,toleranceAt,sqrtR,callScan]
  simp only [Problem.ζ,Problem.M,M₀,Problem.γ,Problem.ρ,Problem.B,Problem.L,Problem.K,
    Problem.N,Problem.factor,Problem.H,Problem.S,Problem.ne,Problem.nc,Problem.nf,Problem.outerDim,
    Params.degree,Params.depth,Params.factor,gain,Real.logb,EAH.radius,EAH.tolerance]
  omega

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1000000 in
theorem signed_ops (P : One.Input J) :
    (Endpoint.signed (Fintype.card J) P.ε).ops = 63 + P.scans := by
  unfold One.Input.scans
  simp only [Endpoint.signed,Scalar.bind,reg,Scalar.mul,Scalar.div,Scalar.add,up,down,nat,
    ln,lg,powNat,inc,lower,meshPower]
  have hv : P.precision = min (P.gap*P.cfg.h/8) (P.δ/8) := rfl
  have hh : P.cfg.h = (1/2:ℝ)^P.shiftLevel := rfl
  have ha : P.cfg.α = P.δ/(8*((Fintype.card J:ℝ)+P.cfg.D)*(Fintype.card J+1)) := rfl
  have hb : P.cfg.β = 1/(32*P.cfg.D) := rfl
  have hd : P.cfg.D = 16*(Fintype.card J:ℝ)*(1+log (1/P.gap)) := rfl
  simp only [hv,hh,ha,hb,hd,One.Input.gap,One.Input.shiftLevel,One.Input.γ,One.Input.τ₀,
    One.Input.mesh,One.Input.δ,One.gain,Params.degree,Real.logb]
  omega

namespace Endpoint
open One Finset
def time (d g h t : ℝ) :=
  lower (reg 1) (reg t +ₛ reg h *ₛ (reg 1 -ₛ reg t *ₛ (reg 1 -ₛ reg g)) /ₛ (reg 4 *ₛ reg d))

def temperature (β h : ℝ) := ln (reg 1 +ₛ reg β) /ₛ reg h

theorem time_spec (d g h t β : ℝ) :
    (time d g h t).val = One.next d g h t ∧
    (temperature β h).val = log (1+β)/h ∧
    (time d g h t).ops + (temperature β h).ops + 1 ≤ 32 :=
  ⟨rfl,rfl,by change 12 ≤ 32;decide⟩

variable {I A : Type} [Fintype I] [Fintype A]

def productLaw (law : Law I) (μ : Law A) :=
  table fun i : I × A => reg (law.w i.1) *ₛ reg (μ.w i.2)

theorem product_spec (law : Law I) (μ : Law A) (ν : Law (I × A)) :
    (productLaw law μ).val = (joint law (fun _ => μ)).w ∧
    (productLaw law μ).ops + (Scalar.positive ν).ops ≤ 4 * Fintype.card (I × A) := by
  refine ⟨rfl,?_⟩
  rw [(Scalar.positive_spec ν).1]
  simp only [productLaw,table,Scalar.mul,reg,sum_const,card_univ,smul_eq_mul]
  omega

end Endpoint
end FixedPoint.Initialize

namespace FixedPoint.Bang.ScanCost
open Scalar Finset

variable {J L H E : Type} [Fintype H] [Fintype L] [Fintype J] [Fintype E]

def normalized (T : ℝ) (ξ : L → H → ℝ) (χ : L → Bool) :=
  (table (weight T ξ χ)).bind fun w =>
    (Scalar.sum univ fun h => reg (w h)).bind fun z =>
      table fun h => (reg (w h)).div (reg z)

theorem normalized_eq (T : ℝ) (ξ : L → H → ℝ) (χ : L → Bool) :
    (normalized T ξ χ).val = fun h => W T ξ χ h / ∑ i, W T ξ χ i := by
  simp only [normalized,Scalar.bind,table,reg,Scalar.sum,Scalar.div,weight,Scalar.add,
    Scalar.mul,unit,norm,W,unitVec,norm₂,pow_two]

theorem distribution_eq [Nonempty H] [DecidableEq L] {T : ℝ} (hT : 0 < T)
    (hc : (Fintype.card L:ℝ) ≤ T) (ξ : L → H → ℝ) (α : L → ℝ)
    (large : ∀ e, ∃ h, α e ≤ |ξ e h|) :
    (normalized T ξ (signs hc ξ).val).val = (distribution hT hc ξ α large).val.w := by
  rw [normalized_eq]
  rfl

theorem normalized_ops (T : ℝ) (ξ : L → H → ℝ) (χ : L → Bool) :
    let h := Fintype.card H
    let l := Fintype.card L
    (normalized T ξ χ).ops = h*(4+l*(2*h+4)) := by
  simp only [normalized,Scalar.bind,table,reg,Scalar.sum,Scalar.div,weight,Scalar.add,
    Scalar.mul,unit,norm,sum_const,card_univ,smul_eq_mul]
  ring

def positions (v : J → E → ℝ) (θ : Law H) (φ : H → J → E → ℝ) :=
  table fun j => table fun e =>
    (Scalar.sum univ fun h => (reg (θ.w h)).mul (reg (φ h j e))).bind fun u =>
      (⟨decide (v j e = 0 ∨ v j e ≠ 1 ∧ 0 ≤ u),3⟩ : Scalar Bool)

theorem positions_eq (v : J → E → ℝ) (θ : Law H) (φ : H → J → E → ℝ) (j : J) (e : E) :
    (positions v θ φ).val j e = true ↔
      v j e = 0 ∨ (v j e ≠ 1 ∧ 0 ≤ pool θ φ j e) := by
  simp only [positions,table,Scalar.bind,Scalar.sum,Scalar.mul,reg,decide_eq_true_eq,pool,Law.avg]

theorem positions_ops (v : J → E → ℝ) (θ : Law H) (φ : H → J → E → ℝ) :
    (positions v θ φ).ops = Fintype.card J * Fintype.card E * (2*Fintype.card H+3) := by
  simp only [positions,table,Scalar.bind,Scalar.sum,Scalar.mul,reg,sum_const,card_univ,smul_eq_mul]
  ring

theorem selection_slot (T : ℝ) (ξ : L → H → ℝ) (χ : L → Bool)
    (v : J → E → ℝ) (θ : Law H) (φ : H → J → E → ℝ)
    {A : ℕ} (ha : 1 ≤ A) (hh : Fintype.card H ≤ A) (hl : Fintype.card L ≤ A)
    (he : Fintype.card J * Fintype.card E ≤ A) :
    (normalized T ξ χ).ops + (positions v θ φ).ops + A ≤ 16*A^3 := by
  rw [normalized_ops,positions_ops]
  calc
    _ ≤ A*(4+A*(2*A+4)) + A*(2*A+3) + A := by gcongr
    _ ≤ _ := by
      have a : A ≤ A^2 := by nlinarith
      have b : A^2 ≤ A^3 := pow_le_pow_right₀ ha (by decide)
      nlinarith

end FixedPoint.Bang.ScanCost

namespace FixedPoint.Stage
open Bang.ScanCost
variable {J : Type} [Fintype J] {P : Problem J} {b : State J}

theorem crossing_slot (s : Stage P b) (ξ : s.r.grid.Active → Hyp J → ℝ)
    (χ : s.r.grid.Active → Bool) (θ : Law (Hyp J)) (q : ∀ l, s.r.grid.Guess l) :
    (normalized s.r.grid.T ξ χ).ops +
      (positions s.r.grid.v θ (fun l => s.r.grid.read (q l).val)).ops +
      P.axes ≤ 16*P.axes^3 := by
  have e : Fintype.card J * Fintype.card (Fin s.r.ne) ≤ P.axes := by
    rw [Fintype.card_fin,s.fine]
    exact P.extents.2.2.2.1
  apply selection_slot _ _ _ _ _ _ P.extents.1 _ _ e
  · rw [Fintype.card_prod,Fintype.card_bool,mul_comm]
    exact P.extents.2.2.1
  · refine (Fintype.card_subtype_le _).trans ?_
    rw [Fintype.card_prod]
    exact e

end FixedPoint.Stage

namespace FixedPoint.Instance
variable {J : Type} [Fintype J] [Nonempty J] [DecidableEq J]

def setupCost (I : Instance J) : ℕ :=
  let d := Fintype.card J
  1 + if I.p = 1 then (Initialize.Endpoint.signed d I.ε).ops
      else (Initialize.finite d I.p I.ε).ops

/-- The first comparison and initialization leave at least 400 of the
fixed slots for other work, independently of every oracle reply. -/
theorem setup_paid (I : Instance J) (O : EAH.Oracle) :
    I.setupCost + 400 ≤ (I.run O).scalarSlots := by
  dsimp only [run,setupCost]
  by_cases h : I.p = 1
  · rw [dif_pos h,if_pos h]
    dsimp only
    have e := Initialize.signed_ops (I.signed h)
    change (Initialize.Endpoint.signed (Fintype.card J) I.ε).ops = _ at e
    rw [e]
    omega
  · rw [dif_neg h,if_neg h]
    dsimp only [Driver.Output.charge]
    have e := Initialize.finite_ops (I.finite h)
    change (Initialize.finite (Fintype.card J) I.p I.ε).ops = _ at e
    rw [e]
    omega

end FixedPoint.Instance
