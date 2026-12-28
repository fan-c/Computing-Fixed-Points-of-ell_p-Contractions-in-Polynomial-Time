import Machine.SimParams

namespace FixedPoint.Online.Proof.Init.Params
open Check One.Paper
variable {x : Input} [NeZero x.d] {P : One.Input (Fin x.d)} {n w : ℕ}

def unitCost (x : Input) := 4096 + 32*(digits x + x.d + L x)
def reserve (x : Input) (n : ℕ) :=
  2*unitCost x + unitCost x*n

structure Writes (x : Input) (n w : ℕ) : Prop where
  gamma : bitsOK w (g x)
  delta : bitsOK w (Params.delta x)
  lambda : bitsOK w (lambdaGoal x)
  spacing : bitsOK w (h x)
  factor : bitsOK w (ratio x)
  cost : bitsOK w (q x)
  price : bitsOK w (cutoff x)
  radius : bitsOK w (rad x)
  decay : ∀ i, i ≤ n → bitsOK w (ratio x ^ i)
  bits : bitsOK w (target x n)

omit [NeZero x.d] in
theorem writes (hw : reserve x n ≤ w) : Writes x n w := by
  let u := unitCost x
  have small : u ≤ w := by unfold reserve at hw;unfold u;omega
  have one := Bits.one
  have two : Bits.Short 1 2 := by simpa using (Bits.small (i:=2) (n:=1) (by decide))
  have four : Bits.Short 2 4 := by simpa using (Bits.small (i:=4) (n:=2) (by decide))
  have c16 : Bits.Short 4 16 := by simpa using (Bits.small (i:=16) (n:=4) (by decide))
  have c64 : Bits.Short 6 64 := by simpa using (Bits.small (i:=64) (n:=6) (by decide))
  have c14 : Bits.Short 14 16384 := by simpa using (Bits.small (i:=16384) (n:=14) (by decide))
  have e := (repr_size x).2
  have d := Bits.small (i:=x.d) Nat.lt_two_pow_self.le
  have l := Bits.small (i:=L x) Nat.lt_two_pow_self.le
  have G := e.div (four.mul d)
  have D := (G.mul e).div c16
  have LC := (two.mul d).div D
  have H := one.div ((((c14.mul d).mul d).mul l).mul l)
  have T := ((two.mul d).mul l).div H
  have F := one.sub (H.div (two.mul d))
  have Q := one.add (one.div ((c64.mul d).mul l))
  have C := D.div ((four.mul (d.add one)).mul (d.add (T.mul H)))
  have R := d.div D
  have pow (i : ℕ) : Bits.Short (u*i) ((ratio x:ℝ)^i) := by
    apply Bits.Short.pow
    unfold ratio h
    push_cast
    apply Bits.Short.up F;unfold u unitCost;omega
  constructor
  · apply fits (n:=digits x+(2+x.d))
    · unfold g;push_cast;exact G
    · apply le_trans _ small;unfold u unitCost;omega
  · apply fits (n:=digits x+(2+x.d)+digits x+4)
    · unfold delta g;push_cast;exact D
    · apply le_trans _ small;unfold u unitCost;omega
  · apply fits (n:=1+x.d+(digits x+(2+x.d)+digits x+4))
    · unfold lambdaGoal delta g;push_cast;exact LC
    · apply le_trans _ small;unfold u unitCost;omega
  · apply fits (n:=0+(14+x.d+x.d+L x+L x))
    · unfold h;push_cast;exact H
    · apply le_trans _ small;unfold u unitCost;omega
  · apply fits (n:=u)
    · simpa only [pow_one,mul_one] using pow 1
    · exact small
  · apply fits (n:=0+(0+(6+x.d+L x))+1)
    · unfold q;push_cast;exact Q
    · apply le_trans _ small;unfold u unitCost;omega
  · apply fits (n:=u)
    · unfold cutoff stages h delta g;push_cast
      apply Bits.Short.up C;unfold u unitCost;omega
    · exact small
  · apply fits (n:=u)
    · unfold rad delta g;push_cast
      apply Bits.Short.up R;unfold u unitCost;omega
    · exact small
  · intro i hi
    apply fits (n:=u*i)
    · rw [Rat.cast_pow];exact pow _
    · exact (Nat.mul_le_mul_left u hi).trans ((Nat.le_add_left _ _).trans hw)
  · apply fits (n:=reserve x n) _ hw
    have a := (c16.mul d).div ((H.up (show _ ≤ u by unfold u unitCost;omega)).mul (pow n))
    have b := (c16.mul d).div D
    rw [target,Rat.cast_max,max_def]
    split
    · unfold delta g;push_cast
      apply Bits.Short.up b
      unfold reserve
      have j : 4+x.d+(digits x+(2+x.d)+digits x+4) ≤ unitCost x := by unfold unitCost;omega
      omega
    · unfold h;push_cast
      apply Bits.Short.up a
      change _ ≤ 2*u+u*n
      have j : 4+x.d ≤ u := by unfold u unitCost;omega
      omega

open ScaleUp
theorem enough :
    ∃ k, ∀ (x : Input) [NeZero x.d] (P : One.Input (Fin x.d)), (x.eps:ℝ) = P.ε →
      reserve x (plan P).K ≤ ceiling x k := by
    have lm : Major SignedCase.x (fun a => L a.x) := by
      apply sm.lower
      intro a
      exact (correct a.x a.P a.eps).l.le
    have u := (const 4096).add ((const 32).mul ((words.add dim).add lm))
    obtain ⟨k,b⟩ := (((const 2).mul u).add (u.mul stepsOK)).cut
    exact ⟨k,fun t _ P e => b ⟨t,P,e⟩⟩

end FixedPoint.Online.Proof.Init.Params
