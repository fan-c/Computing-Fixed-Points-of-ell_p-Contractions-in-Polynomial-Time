import FixedPoint.OpPartition

noncomputable section
open Finset
namespace FixedPoint.Tariff.Finite

open RatGame RatGame.View Can
variable {J : Type} [Fintype J] [Nonempty J] {P : Data J} {s : Scale (P.p-1) P.z}
  {b : Size} {R U : Ports}

open Design

theorem logInputs (P : Data J) :
    ⌈Real.logb 2 (scaleV P)⌉₊+1 ≤ (capacity P).H ∧
    ⌈Real.logb 2 (Design.V P)⌉₊+1 ≤ (capacity P).H := by
  have pp := P.pp
  have four := P.toProblem.base.small (a := 4) (by norm_num) (by norm_num)
  have e := (z_size P).logInv ((four.times P.constants.2.2.1).ln
    (by linarith [P.hp])) P.z_pos (by positivity)
  rw [div_div_eq_mul_div,one_mul] at e
  have t := ((P.toProblem.base.small (a:=192) (by norm_num) (by norm_num)).times
    (P.constants.2.1.pow 2)).times (L_size P)
  have v : 1 ≤ Design.V P := by
    have d := Problem.d_one (J:=J)
    have l : 1 ≤ (L P:ℝ) := by linarith [(lower P).2.2]
    exact one_le_mul_of_one_le_of_one_le (by nlinarith : 1 ≤ 192*(Fintype.card J:ℝ)^2) l
  exact ⟨below (e.log₂.ceil.succ.up P.lift_base) (by decide),
    below ((t.ln v).log₂.ceil.succ.up P.lift_base) (by decide)⟩

set_option maxHeartbeats 1000000 in
def setup (P : Data J) (hp : P.p ∈ₚ R) (he : P.ε ∈ₚ R) :
    Block (capacity P) R 80 (Header (Design.scale P)) := by
  let b := capacity P
  have f := fits P
  have d : Can b R 2 (Fintype.card J:ℝ) := nat _ f.dim
  have d2 : 2 ≤ b.H := le_trans (by decide) b.ample
  have d3 : 3 ≤ b.H := le_trans (by decide) b.ample
  have fp : Can b R 0 P.p := read hp
  have e : Can b R 0 P.ε := read he
  have r := fp.sub one
  have g : Can b R 4 P.γ := e.div ((numeral 8 (by decide)).mul d)
  have p : Can b R 2 (⌈P.p⌉₊:ℝ) := fp.ceil ((Nat.le_of_succ_le f.exp).trans b.pow)
  have m : Can b R 6 P.μ :=
    (g.div two).mul ((e.div (numeral 8 (by decide))).raised p (Nat.le_of_succ_le f.exp))
  have z : Can b R 7 P.z := m.div ((numeral 8 (by decide)).mul d)
  have fee : Can b R 8 P.fee := z.div two
  have w : Can b R 12 (Params.degree P.fee:ℝ) := (one.div fee).logceil two
    (one_div_pos.mpr P.fp) (by norm_num)
      (below ((fee_size P).degree.succ.up P.lift_base) (by decide))
  have mm : Can b R 14 (P.Mbits:ℝ) := (w.div r).ceil
    ((show P.Mbits ≤ b.H by have := f.depth;unfold b;omega).trans b.pow)
  have t : Can b R 15 P.t := half.raised mm (by have := f.depth;unfold b;omega)
  have x : Can b R 8 (scaleV P) := ((numeral 4 (by decide)).mul fp).div z
  have n : Can b R 13 (bits P:ℝ) :=
    ((x.logceil two (zero_lt_one.trans (vpos P)) (by norm_num) (logInputs P).1).div
      (one.minimum r)).ceil ((Nat.le_of_succ_le f.search).trans b.pow)
  have h₀ : Can b R 14 (h P) := half.raised n (Nat.le_of_succ_le f.search)
  have kk : Can b R 18 (k P:ℝ) := (one.div h₀).logceil
    (one.add (one.div ((numeral 4 (by decide)).mul fp))) (one_div_pos.mpr (step P).1)
    (step P).2.2 f.tags
  have gg : Can b R 12 ((shape P).n:ℝ) :=
    (one.div (z.div (numeral 4 (by decide)))).logceil two
      (one_div_pos.mpr (div_pos P.z_pos (by norm_num))) (by norm_num) f.degree
  have ss : Can b R 21 (S P:ℝ) := by
    unfold S Draft.Shape.Key Draft.Shape.Tag
    rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin,
      Fintype.card_option,Fintype.card_fin,Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat,
      Nat.cast_add,Nat.cast_add,Nat.cast_one]
    exact (two.mul (kk.add one)).mul (gg.add one)
  have lb := below ((L_size P).up P.lift_base) (by decide)
  have l : Can b R 24 (L P:ℝ) :=
    ((((numeral 96 (by decide)).mul (d.power d3)).mul ss).mul (one.add mm)).ceil (lb.trans b.pow)
  have v : Can b R 25 (Design.V P) := ((numeral 192 (by decide)).mul (d.power d2)).mul l
  have rb : depth (Design.V P) (P.p-1) ≤ b.H :=
    Nat.lt_two_pow_self.le.trans (below (Design.R_size P) (by decide))
  have dep : Can b R 30 (depth (Design.V P) (P.p-1):ℝ) :=
    ((v.logceil two (mul_pos (mul_pos (by norm_num) (pow_pos
      (by exact_mod_cast Fintype.card_pos) _)) (Lpos P)) (by norm_num) (logInputs P).2).div r).ceil
      (rb.trans b.pow)
  have base : Can b R 31 (Design.R P:ℝ) := by
    rw [Design.R,Nat.cast_pow,Nat.cast_ofNat];exact two.raised dep rb
  have rad := one.div base
  have count : Can b R 32 ((Design.scale P).N:ℝ) := by
    change Can b R 32 ((L P*Design.R P:ℕ):ℝ)
    rw [Nat.cast_mul];exact l.mul base
  have layers : Can b R 37 (Draft.layers P.t (1/Design.R P):ℝ) :=
    (one.div t).logfloor (one.add rad) (one_div_pos.mpr P.tp)
      (lt_add_of_pos_right _ (Design.scale P).small) f.limits.2
  have scaleρ : Can b R 7 P.ρ :=
    (g.mul e).div ((numeral 1024 (by decide)).mul d) |>.up (by decide)
  have rr : Can b R 13 (P.rounds:ℝ) := by
    unfold Data.rounds;push_cast
    exact (((numeral 64 (by decide)).mul d).mul ((one.div scaleρ).logceil two
      (one_div_pos.mpr P.rho_pos) (by norm_num)
        (below (P.rho_size.degree.succ.up P.lift_base) (by decide)))).add one
  have bitsO : Can b R 10 (P.bits:ℝ) :=
    (((numeral 16 (by decide)).mul (d.power d2)).div m).logceil two
      (div_pos (mul_pos (by norm_num) (by positivity)) P.mu_pos) (by norm_num) f.bits
  have aux := ((p.save.pair n.save).pair (mm.save.pair bitsO.save)).pair
    ((dep.save.pair count.save).pair (layers.save.pair rr.save))
  have values := ((g.save.pair m.save).pair (fee.save.pair z.save)).pair
    ((rad.save.pair t.save).pair h₀.save)
  refine (((values.pair aux).pair (gg.save.pair kk.save)).up (l:=80) (by decide)).weaken ?_
  rintro _ sub ⟨⟨⟨⟨⟨g',m'⟩,f',z'⟩,⟨r',t'⟩,h'⟩,⟨⟨_,_⟩,mB,ob⟩,⟨_,cnt⟩,lay,rnd⟩,deg,tags⟩
  exact ⟨sub hp,sub he,g',m',f',z',r',t',h',ob,cnt,deg,tags,rnd,mB,lay,rfl⟩

end FixedPoint.Tariff.Finite
