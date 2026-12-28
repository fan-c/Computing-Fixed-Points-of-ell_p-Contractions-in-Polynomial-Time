import Machine.SimParamBits

namespace FixedPoint.Online.Proof.Init
open Check Cells One.Paper Bits.Signed
open Params (g delta lambdaGoal h stages ratio q cutoff rad epochs target)
variable {S : Type} {p : Env S} [NeZero p.x.d] {P : One.Input (Fin p.x.d)} {level : ℕ}

local instance (s : String) : Decidable (legalName s) := by unfold legalName;infer_instance
local instance (d s : String) : Decidable (other d s) := by unfold other;infer_instance
local instance (s : String) : Decidable (saved s) := by unfold saved;infer_instance
local instance (s : String) : Decidable (clear s) := by unfold clear;infer_instance

theorem lengths (he : (p.x.eps:ℝ) = P.ε) (s : Walk.Fits (p:=p) P level) (eq : p.K = p.W) :
    1 ≤ p.W ∧ p.x.d ≤ p.K ∧ Params.L p.x ≤ p.K ∧ (plan P).K ≤ p.K ∧
      epochs p.x ≤ p.W ∧ lg (target p.x (plan P).K) ≤ p.W := by
  obtain ⟨d,t,k,b,_⟩ := Walk.covers s
  have z := Params.correct _ _ he
  have l : (plan P).Λ ≤ (plan P).K := by
    have r : ((plan P).Λ:ℝ) ≤ (plan P).K := by
      apply le_trans _ (plan P).count
      exact le_mul_of_one_le_left (by positivity) (by linarith [(plan P).dim])
    exact_mod_cast r
  rw [z.l,z.time,z.digits]
  omega

set_option maxHeartbeats 2400000 in
theorem setup (he : (p.x.eps:ℝ) = P.ε) (s : Walk.Fits (p:=p) P level) (eq : p.K = p.W)
    (extra : Params.reserve p.x (plan P).K ≤ p.W) (b : S) :
    ∃ v, Runs p Signed.setup (seed p b) v ∧
      val v.mem (r "rounds") = rounds P ∧ Walk.StoredAxes p P 0 (fun _ => Raw.start) v := by
  let x := p.x
  let n := (plan P).K
  have z := Params.correct _ _ he
  have w := Params.writes extra
  obtain ⟨one,d,l,k,t,bits⟩ := lengths he s eq
  let a := ((seed p b).set "gamma" (g x)).set "delta" (delta x)
  obtain ⟨u,logL,L⟩ := computeLog (d:="Lambda") (p:=p) (a:=a)
    (term:=2*r "d"/r "delta") (by decide)
    (show val a.mem _ = lambdaGoal x from rfl) rfl rfl w.lambda one l (eq ▸ l)
  have dim : num u "d" = x.d := (L.same "d" (by decide)).trans rfl
  have dlta : num u "delta" = delta x := (L.same "delta" (by decide)).trans rfl
  have lim : num u "limit" = p.K := (L.same "limit" (by decide)).trans rfl
  have lambda : num u "Lambda" = (Params.L x:ℚ) := L.count
  let u1 := u.set "h" (h x)
  let u2 := u1.set "steps" (stages x)
  let u3 := u2.set "factor" (ratio x)
  let u4 := u3.set "q" (q x)
  let u5 := u4.set "cutoff" (cutoff x)
  have stepSize : val u.mem (1/(16384*r "d"*r "d"*r "Lambda"*r "Lambda")) = h x := by
    change 1/(16384*num u "d"*num u "d"*num u "Lambda"*num u "Lambda") = _
    rw [dim,lambda];rfl
  have steps : val u1.mem (2*r "d"*r "Lambda"/r "h") = stages x := by
    change 2*num u "d"*num u "Lambda"/h x = _
    rw [dim,lambda];rfl
  have factor : val u2.mem (1-r "h"/(2*r "d")) = ratio x := by
    change 1-h x/(2*num u "d") = _
    rw [dim];rfl
  have prices : val u3.mem (1+1/(64*r "d"*r "Lambda")) = q x := by
    change 1+1/(64*num u "d"*num u "Lambda") = _
    rw [dim,lambda];rfl
  have bound : val u4.mem (r "delta"/(4*(r "d"+1)*(r "d"+r "steps"*r "h"))) = cutoff x := by
    change num u "delta"/(4*(num u "d"+1)*(num u "d"+stages x*h x)) = _
    rw [dlta,dim];rfl
  have radRead : val u5.mem (r "d"/r "delta") = rad x := by
    change num u "d"/num u "delta" = _
    rw [dim,dlta];rfl
  obtain ⟨v,logR,R⟩ := computeLog (d:="radiusBits") (p:=p) (by decide)
    radRead rfl lim w.radius one (z.radius.trans l) (z.radius.trans (eq ▸ l))
  have dimV : num v "d" = x.d := (R.same "d" (by decide)).trans dim
  have count : val v.mem (3*r "d"*r "radiusBits"+1) = epochs x := by
    change 3*num v "d"*num v "radiusBits"+1 = _
    rw [R.count,dimV,epochs];push_cast;rfl
  let v1 := v.set "rounds" (epochs x)
  have f : num v1 "factor" = ratio x := (R.same "factor" (by decide)).trans rfl
  have e : num v1 "steps" = n := (R.same "steps" (by decide)).trans z.count
  obtain ⟨m,decay,D⟩ := computePower (p:=p) f e w.factor k (eq ▸ k) w.decay
  have dimM : num m "d" = x.d := (D.same "d" (by decide)).trans dimV
  have hM : num m "h" = h x := (D.same "h" (by decide)).trans
    ((R.same "h" (by decide)).trans rfl)
  have deltaM : num m "delta" = delta x := (D.same "delta" (by decide)).trans
    ((R.same "delta" (by decide)).trans dlta)
  have limM : num m "limit" = p.K := (D.same "limit" (by decide)).trans
    ((R.same "limit" (by decide)).trans lim)
  have goal : val m.mem (hi (16*r "d"/(r "h"*r "decay")) (16*r "d"/r "delta")) =
      target x n := by
    change max (16*num m "d"/(num m "h"*num m "decay")) (16*num m "d"/num m "delta") = _
    rw [dimM,hM,deltaM,D.power];rfl
  obtain ⟨o,logB,B⟩ := computeLog (d:="B") (p:=p) (by decide) goal rfl limM
    w.bits one (eq.symm ▸ bits) bits
  let o1 := o.set "grid" (2^lg (target x n))
  have dimO : num o1 "d" = x.d := (B.same "d" (by decide)).trans dimM
  obtain ⟨j,init,J⟩ := beginAxes (p:=p) dimO d
  have countOK : bitsOK p.W (stages x) := by rw [show stages x = n from z.count]; exact fit_nat (p:=p) (eq ▸ k)
  have run : Runs p Signed.setup (seed p b) j :=
    .cons (.set rfl w.gamma) (.cons (.set rfl w.delta)
      (.cons logL (.cons (.set stepSize w.spacing) (.cons (.set steps countOK)
      (.cons (.set factor w.factor) (.cons (.set prices w.cost) (.cons (.set bound w.price)
      (.cons logR (.cons (.set count (fit_nat (p:=p) t))
      (.cons decay (.cons logB (.cons (.set (show val o.mem (r "curPow") = _ from B.power)
        (twoPow (p:=p) bits)) (.cons init .skip)))))))))))))
  refine ⟨j,run,?_,j,?_,.refl _⟩
  · rw [reg,J.same _ (by decide)]
    exact (B.same "rounds" (by decide)).trans ((D.same "rounds" (by decide)).trans
      (congrArg (Nat.cast : ℕ → ℚ) z.time))
  have back (s : String) (i : saved s) (i' : s ≠ "grid") (l : other "B" s)
      (c : clear s) : num j s = num v1 s := by
    rw [J.same _ i,show num o1 s = num o s by simp [o1,read_set,i'],B.same s l,D.same s c]
  refine ⟨(J.same "d" (by decide)).trans dimO,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,
    fun i => (J.axes _ i.isLt).axis⟩
  · rw [back _ (by decide) (by decide) (by decide) (by decide)]
    exact (R.same "eps" (by decide)).trans ((L.same "eps" (by decide)).trans rfl)
  · rw [back _ (by decide) (by decide) (by decide) (by decide)];exact e
  · rw [back _ (by decide) (by decide) (by decide) (by decide)]
    change (num v "gamma":ℝ) = _
    rw [R.same _ (by decide)]
    change (num u "gamma":ℝ) = _
    rw [L.same _ (by decide)]
    exact z.gamma
  · rw [J.same _ (by decide)]
    change (num o "h":ℝ) = _
    rw [B.same _ (by decide),hM];exact z.spacing
  · rw [back _ (by decide) (by decide) (by decide) (by decide)]
    change (num v "q":ℝ) = _
    rw [R.same _ (by decide)];exact z.costs
  · rw [back _ (by decide) (by decide) (by decide) (by decide),f];exact z.factor
  · rw [back _ (by decide) (by decide) (by decide) (by decide)]
    change (num v "cutoff":ℝ) = _
    rw [R.same _ (by decide)];exact z.price
  · rw [J.same _ (by decide)]
    exact B.count.trans (congrArg (Nat.cast : ℕ → ℚ) z.digits)
  · rw [J.same _ (by decide)]
    exact congrArg (fun i : ℕ => (2:ℚ)^i) z.digits
  · rw [back _ (by decide) (by decide) (by decide) (by decide)]
    exact (R.same "snap" (by decide)).trans ((L.same "snap" (by decide)).trans rfl)
  · rw [J.same _ (by decide)]
    exact (B.same "limit" (by decide)).trans limM

end FixedPoint.Online.Proof.Init
