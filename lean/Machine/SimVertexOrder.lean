import Machine.SimBandOrder
import Machine.SimBandScan

noncomputable section
namespace FixedPoint.Online.Proof.Selection
open Cells Draft
variable {S : Type} {p : Env S} {a b : Point S} {r₀ ζ : ℝ} {s : Shape r₀ ζ}
    {D : Span} {i w : ℕ} {idx : E}

def left (a : Point S) (i : ℕ) := cell a "1/startOf" i 0
def right (a : Point S) (i : ℕ) := cell a "1/endOf" i 0

structure Pieces (s : Shape r₀ ζ) (D : Span) (w : ℕ) (a : Point S) : Prop where
  half : num a "half" = (s.k+1:ℕ)
  cells : num a "cells" = s.cells D
  start : ∀ t, D.a+(D.b-D.a)*left a (s.address t).val = s.a D t
  stop : ∀ t, D.a+(D.b-D.a)*right a (s.address t).val = s.b D t
  narrow : ∀ t, Bits.Short w (left a (s.address t).val) ∧ Bits.Short w (right a (s.address t).val)
  bits : s.bits ≤ w

def blockAt (s : Shape r₀ ζ) (D : Span) (i : ℕ) :=
  (s.locate D (s.nodeI D i) (s.node_memI D i)).val

def relative (s : Shape r₀ ζ) (D : Span) (i : ℕ) : ℚ :=
  (min i (s.cells D) : ℕ) / (s.cells D:ℚ)

def ratioAt (s : Shape r₀ ζ) (D : Span) (i : ℕ) (a : Point S) :=
  let k := (s.address (blockAt s D i)).val
  (relative s D i - left a k) / (right a k - left a k)

def relCode (idx : E) := set "rel" (lo idx (r "cells") / r "cells")
def thetaCode := set "theta" (((r "rel")-at₁ "startOf" (r "band")) /
    (at₁ "endOf" (r "band")-at₁ "startOf" (r "band")))
def preVertex (idx : E) := relCode idx :: (findBand ++ [thetaCode])
def vertexNames := ["theta","rel","band","lookup"]

theorem relative_eq (s : Shape r₀ ζ) (D : Span) (i : ℕ) :
    D.a + (D.b-D.a)*relative s D i = s.nodeI D i := by
  unfold relative Shape.nodeI Shape.pitchI
  push_cast
  ring

theorem scaled (table : Pieces s D w a) (i : ℕ) :
    (ratioAt s D i a : ℝ) = s.θ D (blockAt s D i) (s.nodeI D i) := by
  have den : D.b-D.a ≠ 0 := (sub_pos.mpr D.lt).ne'
  unfold ratioAt Shape.θ Shape.width
  dsimp only
  rw [Rat.cast_div,Rat.cast_sub,Rat.cast_sub,← relative_eq,← table.stop,← table.start]
  rw [show ∀ x y : ℝ, D.a+(D.b-D.a)*x - (D.a+(D.b-D.a)*y) = (D.b-D.a)*(x-y) by
    intros; ring]
  rw [show ∀ x y : ℝ, D.a+(D.b-D.a)*x - (D.a+(D.b-D.a)*y) = (D.b-D.a)*(x-y) by
    intros; ring,mul_div_mul_left _ _ den]

theorem relative_fits (table : Pieces s D w a) (i : ℕ) :
    Bits.Short (w+w) (relative s D i) := by
  have n := (s.cell_count D).2.trans (Nat.pow_le_pow_right (by decide : 0 < 2) table.bits)
  unfold relative
  rw [Rat.cast_div,Rat.cast_natCast,Rat.cast_natCast]
  exact (Bits.small ((min_le_right i _).trans n)).div (Bits.small n)

def thetaBits (w : ℕ) := w+w+w+1+(w+w+1)

theorem ratio_fits (table : Pieces s D w a) (i : ℕ) :
    Bits.Short (thetaBits w) (ratioAt s D i a) := by
  have short := table.narrow (blockAt s D i)
  unfold ratioAt
  dsimp only
  rw [Rat.cast_div,Rat.cast_sub,Rat.cast_sub]
  exact ((relative_fits table i).sub short.1).div (short.2.sub short.1)

theorem position (table : Pieces s D w a) (i : ℕ) :
    ∀ j, j < 2*(s.k+1) →
      (right a j < relative s D i ↔ j < (s.address (blockAt s D i)).val) := by
  intro j hj
  let t := s.physical.symm ⟨j,hj⟩
  have addr : (s.address t).val = j := congrArg Fin.val (s.physical.apply_symm_apply ⟨j,hj⟩)
  have e := s.firstBand D _ (s.node_memI D i) t
  rw [← table.stop t,addr] at e
  conv_lhs at e => rw [← relative_eq s D i]
  simp only [add_lt_add_iff_left,mul_lt_mul_iff_right₀ (sub_pos.mpr D.lt),Rat.cast_lt] at e
  exact e

theorem prefix_program (table : Pieces s D w a) (input : val a.mem idx = i)
    (space : 2*(s.k+1) ≤ p.K) (bits : 2*(s.k+1) ≤ p.W) (wide : thetaBits w ≤ p.W) :
    ∃ v, Front p (preVertex idx) a v ∧ Same a v vertexNames ∧
      num v "band" = (s.address (blockAt s D i)).val ∧
      (num v "theta":ℝ) = s.θ D (blockAt s D i) (s.nodeI D i) := by
  let z := a.set "rel" (relative s D i)
  have wr : Runs p (relCode idx) a z := by
    apply Runs.set _ (fits (relative_fits table i) (by unfold thetaBits at wide;omega))
    change min (val a.mem idx) (num a "cells") / num a "cells" = _
    rw [table.cells,input,← Nat.cast_min];rfl
  have len : ⌊2*num z "half"⌋₊ = 2*(s.k+1) := by
    change ⌊2*num a "half"⌋₊ = _
    rw [table.half,← Nat.cast_ofNat (R:=ℚ) (n:=2),← Nat.cast_mul,Nat.floor_natCast]
  let t := blockAt s D i
  obtain ⟨v,run,fr,band⟩ := findBand_spec (p:=p) len (position table i)
    (s.address t).isLt space bits
  let out := v.set "theta" (ratioAt s D i a)
  have save : Runs p thetaCode v out := by
    apply Runs.set _ (fits (ratio_fits table i) wide)
    change (num v "rel" - cell v "1/startOf" ⌊num v "band"⌋₊ 0) /
      (cell v "1/endOf" ⌊num v "band"⌋₊ 0-cell v "1/startOf" ⌊num v "band"⌋₊ 0) = _
    rw [band,Nat.floor_natCast,fr.num _ (by decide),fr.cell _ (by decide),fr.cell _ (by decide)]
    rfl
  have frame : Same a v vertexNames := by
    have first : Same a z vertexNames := (Same.refl a).set (by decide) _
    refine first.trans ⟨fr.state,fr.past,fr.reply,?_⟩
    exact fun s no => fr.heap _ (fun yes => no (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ yes)))
  exact ⟨out,.cons wr (run.append (.cons save .nil)),frame.set (by decide) _,band,scaled table i⟩

end FixedPoint.Online.Proof.Selection
