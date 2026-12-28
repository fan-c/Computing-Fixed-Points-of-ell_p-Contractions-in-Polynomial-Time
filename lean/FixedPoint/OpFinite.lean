import FixedPoint.OpRun

noncomputable section
open Finset
namespace FixedPoint.Tariff.Finite

open RatGame RatGame.View Can
variable {J : Type} [Fintype J] [Nonempty J] {P : Data J} {s : Scale (P.p-1) P.z}
  {b : Size} {R U : Ports}

open RatGame.Design

def capacity (P : Data J) : Size :=
  ⟨⌈P.envelope.x ^ 400⌉₊, by
    have g := P.envelope.large
    have e : P.envelope.x ≤ P.envelope.x ^ 400 := le_self_pow₀ P.envelope.one (by decide)
    exact_mod_cast (show (1024:ℝ) ≤ (⌈P.envelope.x ^ 400⌉₊:ℝ) from
      le_trans (by linarith : (1024:ℝ) ≤ P.envelope.x) (e.trans (Nat.le_ceil _)))⟩

theorem limit (P : Data J) (k : ℕ) :
    ((capacity P).H^k:ℝ) ≤ P.bound (401*k) := by
  apply P.to_paper
  have h : P.envelope.Fits 400 (P.envelope.x ^ 400) :=
    ⟨by exact pow_nonneg P.envelope.pos.le _,le_rfl⟩
  exact h.ceil.pow k

omit [Nonempty J] in
theorem below {n i : ℕ} (g : P.envelope.Fits i n) (e : i ≤ 400) :
    n ≤ (capacity P).H :=
  Nat.cast_le.mp ((g.relax e).upper.trans (Nat.le_ceil _))

structure Fits (b : Size) (s : Scale (P.p-1) P.z) : Prop where
  d : 2*Fintype.card J ≤ b.H
  exp : ⌈P.p⌉₊+1 ≤ b.H
  bits : P.bits+1 ≤ b.H
  depth : P.Mbits+7 ≤ b.H
  tags : s.shape.k+1 ≤ b.H
  degree : s.shape.n+1 ≤ b.H
  search : s.shape.bits+1 ≤ b.H
  basis : Fintype.card s.shape.Key ≤ b.H
  marks : Fintype.card s.Mark ≤ b.H
  edges : s.N+1 ≤ b.H
  ticks : P.rounds ≤ b.H
  knots : P.rounds*(3*(s.N+1)+1)+2 ≤ b.H
  fine : Inner.dim s.shape ≤ b.H
  coarse : View.dim s ≤ b.H
  inside : Inner.steps s.shape ≤ b.H
  outside : View.steps s ≤ b.H
  bang : Fintype.card J*(s.N-1) ≤ b.H
  flips : Flip.flipBudget (Fintype.card (Hyp J)) (View.T s) ≤ b.H

theorem fits (P : Data J) : Fits (capacity P) (Design.scale P) := by
  have d := P.constants.2.1.up P.lift_base
  have two := P.envelope.small (a:=2) (by norm_num) (by norm_num)
  have three := P.envelope.small (a:=3) (by norm_num) (by norm_num)
  have nine := P.envelope.small (a:=9) (by norm_num) (by norm_num)
  have t := (rounds_size P).up P.lift_base
  have N := N_size P
  have j := d.times (N.weaken (c:=(((Design.scale P).N-1:ℕ):ℝ)) (by positivity)
    (by exact_mod_cast Nat.sub_le _ _))
  have l : P.envelope.Fits 2 (Fintype.card (Hyp J)) := by
    rw [Fintype.card_prod,Fintype.card_bool,Nat.cast_mul,Nat.cast_ofNat]
    exact d.times two
  constructor
  · apply below (P:=P) (i:=2) _ (by decide)
    rw [Nat.cast_mul,Nat.cast_ofNat]
    exact two.times d
  · exact below ((P.constants.2.2.1.ceil.up P.lift_base).succ) (by decide)
  · exact below ((oracle_bits P).up P.lift_base).succ (by decide)
  · have h : P.envelope.Fits 12 ((P.Mbits+1:ℕ):ℝ) := by
      rw [Nat.cast_succ,add_comm];exact (width_size P).up P.lift_base
    exact below h.succ.succ.succ.succ.succ.succ (by decide)
  · exact below ((k_size P).up P.lift_base).succ (by decide)
  · exact below ((degree_size P).up P.lift_base).succ (by decide)
  · exact below ((bits_size P).up P.lift_base).succ (by decide)
  · exact below ((S_size P).up P.lift_base) (by decide)
  · exact below (mark_bound P) (by decide)
  · exact below N.succ (by decide)
  · exact below t (by decide)
  · apply below (P:=P) (i:=150) _ (by decide)
    rw [Nat.cast_add,Nat.cast_mul,Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat,Nat.cast_ofNat]
    exact ((t.times ((three.times N.succ).plus P.envelope.unit)).plus two).relax (by decide)
  · exact below (axes P).1 (by decide)
  · exact below (axes P).2 (by decide)
  · exact below (cuts P).1 (by decide)
  · exact below (cuts P).2 (by decide)
  · apply below (P:=P) (i:=92) _ (by decide)
    rw [Nat.cast_mul];exact j
  · exact below ((nine.times l).times (j.pow 2)).floor.succ (by decide)

omit [Nonempty J]
theorem Fits.dim (f : Fits b s) : Fintype.card J ≤ b.H := by have := f.d;omega

theorem Fits.hyp (f : Fits b s) : Fintype.card (Hyp J) ≤ b.H := by
  rw [Fintype.card_prod,Fintype.card_bool,mul_comm];exact f.d

theorem Fits.edge (f : Fits b s) : Fintype.card s.Edge ≤ b.H := by simpa using f.edges

end FixedPoint.Tariff.Finite
