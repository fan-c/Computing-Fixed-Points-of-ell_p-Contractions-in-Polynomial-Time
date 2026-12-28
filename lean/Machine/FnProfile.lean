import Machine.FnBoot

noncomputable section
namespace FixedPoint.Online.Proof.Rational
open Bits Cells Selection RatGame
variable {S : Type} {p : Env S} {a v u : Point S} {m n i j k w : ℕ}
  {b : Tariff.Size} {D : Band b} {x y r₀ : ℝ}

open Design
variable {J : Type} [Fintype J] [Nonempty J] {X : Data J} {B : Band (Tariff.Finite.capacity X)}
local instance (s : String) : Decidable (Init.legalName s) := by unfold Init.legalName;infer_instance
local instance (d s : String) : Decidable (Init.other d s) := by unfold Init.other;infer_instance

open Slices
variable {u₀ : Profile} {st : FixedPoint.State J} {d : J}

structure Measured (X : Data J) (u₀ : Profile) (w : ℕ) : Prop where
  len : u₀.n ≤ Game.H X
  width : ∀ i, Short w (u₀.edge i)
  height : ∀ i, Short w (u₀.weight i)
  pos : ∀ i, 0 < u₀.weight i
  inverse : ∀ {st : FixedPoint.State J} {d : J}, u₀.Models st d → ∀ x, x ∈ Set.Icc (0:ℝ) 1 →
    On (Game.base X) (st.cdf d x) → Short w x

theorem measured [DecidableEq J] {z : Bank (Design.scale X) (n+1)}
    (hn : n+1 ≤ X.rounds) (rd : Game.Ready z) (room : Game.size X ≤ w) (d : J) :
    Measured X (z.axis d) w := by
  have f := Tariff.Finite.fits X
  have len : (z.axis d).n ≤ Game.H X := by
    have m := (z.size d).trans (Nat.mul_le_mul_right _ (Nat.sub_le _ _))
    have size := (z.axis d).size
    have := f.knots
    unfold Game.H;omega
  let i := X.rounds-(n+1)
  have dur : i+1 ≤ Game.H X := by
    have := f.ticks
    unfold Game.H i;omega
  obtain ⟨_,e,h⟩ := Game.reload rd room d
  obtain ⟨D,C,g,t⟩ := rd d
  obtain ⟨bi,bp,bh⟩ := Game.base_scale X
  obtain ⟨ci,cp,ch⟩ := g.product
  have bound : Game.base X * Game.massKeys (z.axis d) C ≤ 2^Game.delta X := by
    unfold Game.delta;rw [pow_add]
    have elapsed : X.rounds-(n+1) ≤ Game.H X := le_trans (Nat.sub_le _ _) f.ticks
    exact mul_le_mul bh (ch.trans (grow
      (Nat.mul_le_mul (Nat.mul_le_mul_left _ elapsed) len))) cp.le (by positivity)
  have big : D * Game.base X * Game.massKeys (z.axis d) C ≤ 2^w := by
    rw [mul_assoc]
    have hi : Game.delta X*(i+1) ≤ w := (Nat.mul_le_mul_left _ dur).trans
      ((Nat.le_add_right _ _).trans room)
    apply le_trans _ (grow hi)
    rw [Nat.mul_succ,pow_add]
    exact mul_le_mul t bound (mul_pos bp cp).le (by positivity)
  refine ⟨len,e,h,?_,?_⟩
  · intro k
    exact pos_of_mul_pos_right (g.active _) g.cp.le
  · intro s d m x hx val
    exact (g.inverse m bi hx val).short ((g.whole.mul bi).mul ci)
      (mul_pos (mul_pos g.pos bp) cp) big hx

def Measured.curve (g : Measured X u₀ w) : Curve u₀.n where
  e := u₀.edge
  u := u₀.weight
  first := u₀.first_edge
  last := u₀.last_edge
  step _ h := (u₀.interval h).2.1
  positive i _ := g.pos i

theorem Measured.widths (g : Measured X u₀ w) : Width g.curve w :=
  ⟨fun i _ => g.width i,fun i _ => g.height i⟩

theorem Measured.reads (g : Measured X u₀ w) (h : Axis a j u₀) : Reads a j g.curve :=
  ⟨h.count,h.edge,h.height⟩

theorem Measured.integral (g : Measured X u₀ w) (x : ℝ) :
    g.curve.area x = u₀.primitive x-u₀.primitive 0 := by
  unfold Curve.area Profile.primitive
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro k hk
  obtain ⟨l,_,_⟩ := u₀.interval (Finset.mem_range.mp hk)
  rw [← mul_sub,Profile.clamp,Profile.clamp,
    max_eq_left ((min_le_left 0 _).trans l),← max_sub_sub_right,sub_self]
  rfl

end FixedPoint.Online.Proof.Rational
