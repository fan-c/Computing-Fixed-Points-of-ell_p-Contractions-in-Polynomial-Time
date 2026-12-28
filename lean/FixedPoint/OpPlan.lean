import FixedPoint.OpRun

noncomputable section
open Finset
namespace FixedPoint.Tariff.Signed

open One One.Paper Can
variable {J : Type} [Fintype J] [Nonempty J] {P : Input J} {b : Size} {R S : Ports}

def capacity (P : Input J) : Size :=
  ⟨1024 + 8*(Fintype.card J+(plan P).Λ+(plan P).K+rounds P+(plan P).bits+
    poolLimit (Fintype.card J)+1), by omega⟩

structure Fits (b : Size) (P : Input J) : Prop where
  axes : 2*Fintype.card J+1 ≤ b.H
  pool : poolLimit (Fintype.card J) ≤ b.H
  limit : (plan P).K+1 ≤ b.H
  precision : (plan P).bits+1 ≤ b.H
  lambda : (plan P).Λ+1 ≤ b.H
  outer : 2*rounds P+4 ≤ b.H

theorem fits (P : Input J) : Fits (capacity P) P := by
  constructor <;> simp only [capacity] <;> omega

theorem size_bound (P : Input J) :
    let d := Fintype.card J
    let m := (plan P).Λ
    let k := 32768*d^3*m^3
    (capacity P).H ≤ 1024 + 8*(d+m+k+(3*d*m+1)+(4+k+k+m)+poolLimit d+1) := by
  have h := (plan P).bits_bound
  have e := (budget_scale P).2
  have r := rounds_bound P
  simp only [capacity]
  omega

structure Header (P : Input J) (S : Ports) where
  dim : (plan P).d ∈ₚ S
  step : (plan P).h ∈ₚ S
  ratio : (plan P).q ∈ₚ S
  cut : (plan P).ζ ∈ₚ S
  scale : (γ P) ∈ₚ S
  stop : P.τ₀ ∈ₚ S
  tol : (plan P).d*(plan P).Δ ∈ₚ S
  horizon : (rounds P:ℝ) ∈ₚ S
  ticks : ((plan P).K:ℝ) ∈ₚ S
  bits : ((plan P).bits:ℝ) ∈ₚ S

def Header.mono (u : Header P R) (h : R ⊑ₚ S) : Header P S :=
  ⟨h u.dim,h u.step,h u.ratio,h u.cut,h u.scale,h u.stop,h u.tol,h u.horizon,h u.ticks,h u.bits⟩

def setup (c : Fits b P) (e : P.ε ∈ₚ R) : Block b R 44 (Header P) := by
  have hd : Fintype.card J ≤ b.H := by have := c.axes;omega
  have d : Can b R 2 (plan P).d := Can.nat _ hd
  have w : Can b R 0 8 := numeral 8 (by decide)
  have v : Can b R 0 4 := numeral 4 (by decide)
  have u : Can b R 0 16 := numeral 16 (by decide)
  have g : Can b R 4 (γ P) := (read e).div (v.mul d)
  have t : Can b R 1 P.τ₀ := (read e).div two
  have a : Can b R 6 (plan P).δ := (g.mul t).div w
  have d2 : 2 ≤ b.H := le_trans (by decide) b.ample
  have d3 : 3 ≤ b.H := le_trans (by decide) b.ample
  have m : Can b R 10 ((plan P).Λ:ℝ) :=
    ((two.mul d).div a).logceil two (div_pos (mul_pos (by norm_num) (plan P).dp)
      (plan P).pos) (by norm_num) c.lambda
  have h : Can b R 13 (plan P).h :=
    ((one.div w).power d2).div (((numeral 256 (by decide)).mul (d.power d2)).mul (m.power d2))
  have q : Can b R 13 (plan P).q := one.add ((one.div w).div ((w.mul d).mul m))
  have k : Can b R 12 ((plan P).K:ℝ) := by
    rw [(budget_scale P).2]
    push_cast
    have z : Can b R 1 32768 := by
      have r := (numeral (b:=b) (R:=R) 256 (by decide)).mul (numeral 128 (by decide))
      norm_num at r
      exact r
    exact (z.mul (d.power d3)).mul (m.power d3)
  have cut : Can b R 17 (plan P).ζ :=
    a.div ((v.mul (d.add one)).mul (d.add (k.mul h)))
  have req : Can b R 21 (plan P).required :=
    (((u.mul d).div (h.mul (one.sub (one.sub ((one.sub (h.div (two.mul d))).raised k (by have := c.limit;omega)))))).maximum ((u.mul d).div a)).up (by decide)
  have bits : Can b R 24 ((plan P).bits:ℝ) :=
    req.logceil two (plan P).req (by norm_num) c.precision
  have tol : Can b R 26 ((plan P).d*(plan P).Δ) :=
    d.mul (half.raised bits (by have := c.precision;omega))
  have bound : ⌈Real.logb 2 (1/ρ P)⌉₊+1 ≤ b.H := by
    have j := Fintype.card_pos (α:=J)
    have hh := c.outer
    unfold rounds at hh
    have := Nat.mul_le_mul_right ⌈Real.logb 2 (1/ρ P)⌉₊ (show 1 ≤ 3*Fintype.card J by omega)
    omega
  have r : Can b R 13 (rounds P:ℝ) := by
    unfold rounds
    push_cast
    exact (((numeral 3 (by decide)).mul d).mul
      ((one.div (a.div d)).logceil two (one_div_pos.mpr (radius P).1) (by norm_num) bound)).add one
  have f := (d.save.pair h.save).pair ((q.save.pair cut.save).pair
    ((g.save.pair t.save).pair ((tol.save.pair r.save).pair (k.save.pair bits.save))))
  refine (f.up (l:=44) (by decide)).weaken ?_
  rintro _ _ ⟨⟨x,y⟩,⟨z,o⟩,⟨i,j⟩,⟨l,n⟩,p,s⟩
  exact ⟨x,y,z,o,i,j,l,n,p,s⟩

end FixedPoint.Tariff.Signed
