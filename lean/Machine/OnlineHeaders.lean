import Machine.OnlineCheck

namespace FixedPoint.Online.Check
open One.Paper RatGame
variable {d : ℕ} [NeZero d]

def oneDelta (d : ℕ) (e : ℚ) := e/(4*d)*(e/2)/8
def oneL (d : ℕ) (e : ℚ) := lg (2*(d:ℚ)/oneDelta d e)
def oneH (d : ℕ) (e : ℚ) := ((1:ℚ)/8)^2/(256*(d:ℚ)^2*(oneL d e:ℚ)^2)
def oneK (d : ℕ) (e : ℚ) := 32768*d^3*(oneL d e)^3
def oneB (d : ℕ) (e : ℚ) :=
  lg (max (16*(d:ℚ)/(oneH d e*(1-oneH d e/(2*d))^oneK d e)) (16*(d:ℚ)/oneDelta d e))

theorem oneB_eq {e : ℚ} (P : One.Input (Fin d)) (he : (e:ℝ) = P.ε) :
    oneB d e = (plan P).bits := by
  have a : (oneDelta d e:ℝ) = (plan P).δ := by
    simp [oneDelta,plan,γ,One.Input.τ₀,he]
  have b : ((2*(d:ℚ)/oneDelta d e:ℚ):ℝ) = 2*(plan P).d/(plan P).δ := by
    rw [Rat.cast_div,Rat.cast_mul,a];simp [plan]
  have c : oneL d e = (plan P).Λ := by
    have pos := (plan P).pos
    have dp := (plan P).dp
    rw [oneL,lg_cast (by rw [b];positivity),b];rfl
  have dd : (d:ℝ) = (plan P).d := by simp [plan]
  have f : (oneH d e:ℝ) = (plan P).h := by
    unfold oneH;push_cast;rw [dd,c];rfl
  have g : oneK d e = (plan P).K := by
    rw [oneK,c,Plan.K,← dd,Nat.floor_natCast]
  have z : ((max (16*(d:ℚ)/(oneH d e*(1-oneH d e/(2*d))^oneK d e))
      (16*(d:ℚ)/oneDelta d e):ℚ):ℝ) = (plan P).required := by
    rw [Rat.cast_max]
    push_cast
    rw [dd,a,f,g,Plan.required,Plan.time,sub_sub_cancel]
  rw [oneB,lg_cast (by rw [z];exact (plan P).req),z]
  rfl

def margin (d : ℕ) (p e : ℚ) := (e/(8*d))/2*(e/8)^⌈p⌉₊
def feeQ (d : ℕ) (p e : ℚ) := margin d p e/(8*d)/2
def manyB (d : ℕ) (p e : ℚ) := lg (16*(d:ℚ)^2/margin d p e)
def manyM (d : ℕ) (p e : ℚ) := ⌈(lg (1/feeQ d p e):ℚ)/(p-1)⌉₊

theorem many_eq {e p : ℚ} (P : Data (Fin d)) (hp : (p:ℝ) = P.p) (he : (e:ℝ) = P.ε) :
    manyB d p e = P.bits ∧ manyM d p e = P.Mbits := by
  have a : (margin d p e:ℝ) = P.μ := by
    simp [margin,up_cast,hp,he,Data.μ,margin₀,Problem.γ]
  have b : (feeQ d p e:ℝ) = P.fee := by
    rw [feeQ,Rat.cast_div,Rat.cast_div,a]
    simp [Data.fee,Data.z,RatGame.tolerance,Data.μ]
  have c : ((16*(d:ℚ)^2/margin d p e:ℚ):ℝ) = 16*(Fintype.card (Fin d):ℝ)^2/P.μ := by
    rw [Rat.cast_div,a];simp
  have f : ((1/feeQ d p e:ℚ):ℝ) = 1/P.fee := by rw [Rat.cast_div,b,Rat.cast_one]
  have pos := P.mu_pos
  have pf := P.fp
  constructor
  · rw [manyB,lg_cast (by rw [c];positivity),c];rfl
  · rw [manyM,up_cast,Rat.cast_div,Rat.cast_natCast,Rat.cast_sub,Rat.cast_one,hp,
      lg_cast (by rw [f];positivity),f];rfl

end FixedPoint.Online.Check
