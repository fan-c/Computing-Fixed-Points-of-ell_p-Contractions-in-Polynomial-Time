import RationalEAH
import Machine.SimService

noncomputable section
namespace FixedPoint.ServiceBridge
open Finset
open Online Online.Check Online.Proof Online.Proof.Dialog PolyOracle.Provider
variable {G : Game} {P : Window G.n} {ms : List G.M} {rows : List (Row G.n)}

theorem next_width {b : Tariff.Size} (D : Bits.Band b) (i : ℕ) :
    D.W i * b.H^6 ≤ D.W (i+1) := by
  refine le_trans ?_ (D.table i)
  apply Nat.mul_le_mul_left
  exact (b.grow (by decide : 6 ≤ 104)).trans
    ((Nat.le_succ _).trans (Nat.le_self_pow (by decide : (2:ℕ) ≠ 0) _))


structure Header (G : Game) (P : Window G.n) : Prop where
  fee : (P.fee:ℝ) = G.fee
  low : ∀ i, (P.lo i:ℝ) = G.B.lo (G.order i)
  high : ∀ i, (P.hi i:ℝ) = G.B.hi (G.order i)
  small : DataSmall P (G.D.W G.side.input)

def window (n : ℕ) (l : List ℚ) : Window n :=
  ⟨fun i => part l (2+i.val),fun i => part l (2+n+i.val),part l 1⟩

theorem headers {l : List ℚ} (h : Opening G l) : Header G (window G.n l) := by
  refine ⟨h.fee,h.low,h.high,⟨?_,fun i => ?_,fun i => ?_⟩⟩
  · simp only [window,h.fee];exact h.short.1
  · simp only [window,h.low];exact (h.short.2 _).1
  · simp only [window,h.high];exact (h.short.2 _).2

theorem Header.good (h : Header G P) : Good P := by
  haveI := G.nonempty
  refine ⟨Fintype.card_pos,fun i => ?_,h.fee.symm ▸ G.slack⟩
  simp only [Window.box,h.low,h.high]
  exact G.valid _

theorem Header.cap (h : Header G P) : P.N = G.N := by
  rw [Window.N,h.fee];rfl

def pack {n : ℕ} (b : ℚ) (q : Fin n → ℚ) := b :: List.ofFn q

theorem packed {n : ℕ} (b : ℚ) (q : Fin n → ℚ) (i : Fin n) :
    part (pack b q) (1+i.val) = q i := by
  simp [part,pack,Nat.add_comm 1,i.isLt]

def asPoint (G : Game) (q : Fin G.n → ℚ) (j : G.I) : ℝ := q (G.order.symm j)

theorem center {u : Proxy G.n} (h : Header G P) (z : Waiting P rows u) :
    Center G (pack 0 (clip P u)) (asPoint G (clip P u)) := by
  obtain ⟨a,b,_⟩ := query z h.small
  refine ⟨by simp [pack],rfl,fun i => by simp [packed,asPoint],fun i => ?_,fun i => ?_⟩
  · have v := a (G.order.symm i)
    simpa only [PolyOracle.EAH.Box.inside,Window.box,gradient,h.low,h.high,
      Equiv.apply_symm_apply,asPoint] using v
  · apply Bits.Short.up (a:=b (G.order.symm i))
    have q : G.n ≤ G.b.H := G.dim
    have v := G.D.base G.side.input
    have r := G.b.ample
    have t := Nat.mul_le_mul_left (G.D.W G.side.input)
      ((show 3 ≤ G.b.H by omega).trans (Nat.le_self_pow (by decide : 6 ≠ 0) _))
    apply le_trans _ (next_width G.D _)
    omega

structure Aligned (G : Game) (r : Row G.n) (m : G.M) : Prop where
  c : (r.c:ℝ) = G.U.c m
  g : ∀ i, (r.g i:ℝ) = G.U.g m (G.order i)
  small : InputRow r (G.D.W G.side.row)

def row (n : ℕ) (l : List ℚ) : Row n := ⟨part l 0,fun i => part l (1+i.val)⟩

theorem Aligned.pay {r : Row G.n} {m : G.M} (a : Aligned G r m) (x : G.I → ℝ) :
    r.pay (x ∘ G.order) = G.U.u m x := by
  simp only [Row.pay,a.c,a.g,Function.comp_apply,EAH.Rows.u]
  rw [G.order.sum_comp (fun i => G.U.g m i * x i)]

theorem cut {l : List ℚ} {m : G.M} {u : Proxy G.n}
    (c : Cut G (asPoint G (clip P u)) m l) :
    Aligned G (row G.n l) m ∧ LegalRow P u (row G.n l) := by
  have a : Aligned G (row G.n l) m := by
    refine ⟨c.intercept,c.slope,?_,fun i => ?_⟩
    · simp only [row,c.intercept]; exact c.short.1
    · simp only [row,c.slope]; exact c.short.2 _
  refine ⟨a,?_,fun i => ?_⟩
  · have k : asPoint G (clip P u) ∘ G.order = gradient (clip P u) := by
      funext i; simp [gradient,asPoint]
    rw [← k,a.pay]; exact c.ger
  rw [a.g];exact G.U.bounded _ _

abbrev Paired (G : Game) := List.Forall₂ (Aligned G)

theorem extend {r : Row G.n} {m : G.M} (h : Paired G rows ms) (k : Aligned G r m) :
    Paired G (rows++[r]) (ms++[m]) := by
  induction h with
  | nil => exact .cons k .nil
  | cons a _ ih => exact .cons a ih

end FixedPoint.ServiceBridge
