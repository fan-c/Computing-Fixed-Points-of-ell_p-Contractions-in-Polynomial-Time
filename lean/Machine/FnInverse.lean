import Machine.FnProfile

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

theorem Measured.target (g : Measured X u₀ w) (m : u₀.Models st d) (h : Axis a j u₀)
    (hx : x ∈ Set.Icc (0:ℝ) 1) :
    st.cdf d x * (cell a "1/Z" j 0:ℝ) = g.curve.cdf 0 x := by
  obtain ⟨t,_,f⟩ := m.mass
  have total := f 1
  rw [min_self,min_eq_right zero_le_one,(Profile.ends_cdf st d).2,mul_one] at total
  have actual := f x
  rw [min_eq_left hx.2,min_eq_right hx.1] at actual
  rw [h.mass,total,Curve.cdf,zero_mul,add_zero,g.integral,actual,mul_comm]

theorem roomSize (B : Band b) (i : ℕ) (len : n ≤ b.H) :
    Slices.room n (B.W i) ≤ B.W (i+1) := by
  have e := Nat.mul_le_mul len (show 3*B.W i+2 ≤ 64*B.W i+64 by omega)
  unfold Slices.room
  exact le_trans (by omega) (enlarge B i)

theorem invertRun {e : E} (h : Budget p X B) (g : Measured X u₀ (B.W 0))
    (m : u₀.Models st d) (data : Axis a j u₀) (index : num a "j" = j)
    (len : j < Fintype.card J) (hx : x ∈ Set.Icc (0:ℝ) 1)
    (onGrid : On (Game.base X) (st.cdf d x))
    (prob : (val ((a.set "ja" j).set "bias" 0).mem e:ℝ) = st.cdf d x) :
    ∃ v, Runs p (invert (r "j") e 0) a v ∧ Same a v Slices.scratch ∧ (num v "inv":ℝ) = x := by
  have cap : Slices.room u₀.n (B.W 0) ≤ B.W 1 := roomSize B 0 g.len
  have valWidth := g.inverse m x hx onGrid
  have need : Short (B.W 1) (g.curve.cdf 0 x) := by
    rw [Curve.cdf,zero_mul,add_zero]
    apply (g.widths.area valWidth).up
    unfold Slices.room at cap
    omega
  have ext : Width g.curve (B.W 1) :=
    ⟨fun i _ => (g.width i).up (B.mono (by decide)),
      fun i _ => (g.height i).up (B.mono (by decide))⟩
  have ready : Slices.Ready p a j (B.W 1) g.curve 0 x :=
    ⟨g.reads data,ext,Bits.zero.up (Nat.zero_le _),le_rfl,need,
      valWidth.up (B.mono (by decide)),(hx),(roomSize B 1 g.len).trans (h.cap (by decide))⟩
  have ok : j ≤ p.W := (len.le.trans (Tariff.Finite.fits X).dim).trans h.digit
  refine Slices.run ready (axis:=r "j") (prob:=e) (extra:=0) index ok
    (show ((0:ℚ):ℝ) = 0 from Rat.cast_zero) ?_ (g.len.trans h.fuel)
  intro q q0
  have z : q = 0 := by exact_mod_cast q0
  rw [z,add_zero,prob,g.target m data hx]

theorem gameSize [NeZero p.x.d] (P : Problem (Fin p.x.d)) (level : ℕ) :
    Game.size (rounded P p.x.snap) ≤ (boardWidth p P level).W 0 :=
  (Nat.le_add_left _ (digits p.x)).trans Bits.seed

end FixedPoint.Online.Proof.Rational
