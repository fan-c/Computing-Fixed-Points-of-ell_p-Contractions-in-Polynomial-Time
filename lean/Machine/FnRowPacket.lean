import Machine.FnStamp

noncomputable section
namespace FixedPoint.Online.Proof.Rational
open Bits Cells Selection RatGame
variable {S : Type} {p : Env S} {a v u : Point S} {m n i j k w : ℕ}
  {b : Tariff.Size} {D : Band b} {x y r₀ : ℝ}

open Design
variable {D : ℕ} [NeZero D] {X : Data (Fin D)} {B : Band (Tariff.Finite.capacity X)}
  {b₀ : FixedPoint.State (Fin D)} {w₀ : View b₀} {d : Fin D} {t : (Design.scale X).Mark}
  {l : Hyp (Fin D)}

open Dialog Check

variable {key : Fin D → Fin (scale X).N} {wit : w₀.Witness (scale X) key}
variable {move : w₀.Move (scale X)}

structure Mapped (X : Data (Fin D)) (w : View b₀) (m : w.Move (scale X))
    (a : Point S) (n : ℕ) (v : Point S) : Prop where
  same : Same a v rowWireNames
  head : (wire v 0:ℝ) = (w.rows (scale X)).c m
  slots : ∀ i : Fin (nc X), i.val < n → (wire v (1+i.val):ℝ) =
    (w.rows (scale X)).g m ((orders X).cols i)

theorem Mapped.set (g : Mapped X w₀ move a n v) (i : ℕ) :
    Mapped X w₀ move a n (v.set "u" i) := ⟨g.same.set (by decide) _,g.head,g.slots⟩

set_option maxHeartbeats 1600000 in
theorem mapEntry (h : Budget p X B) (g : StoredMove X B w₀ a m move) (c : Constants p X a)
    (idx : num a "outer" = m) (j : Fin (Fintype.card (Hyp (Fin D)))) (k : Fin (linear X))
    (f : Mapped X w₀ move a (flat j k) v) (u : num v "u" = j.val) :
    ∃ y, Runs p sendRowCmd (v.set "a" k.val) y ∧
      Mapped X w₀ move a (flat j k+1) y ∧ num y "u" = j.val := by
  obtain ⟨l,rfl⟩ := (hypOrder D).surjective j
  obtain ⟨t,rfl⟩ := (coordinates X).surjective k
  let j := hypOrder D l
  let k := coordinates X t
  let i := (orders X).cols.symm (l,t)
  have pos : i.val = flat j k := by
    unfold i j k flat;rw [place,hypVal,coordsAt]
  let b := v.set "a" k.val
  have fr : Same a b rowWireNames := f.same.set (by decide) _
  have row : StoredMove X B w₀ b m move :=
    g.copy (fun s e _ _ => fr.heap s ((by decide : ∀ n ∈ savedKeys, n ∉ rowWireNames) s e) _ _ _)
  have entry := readRow row ((fr.num _ (by decide)).trans idx) l t
    (by rw [← hypVal];exact u) (by rw [← coordsAt];rfl)
  have index : ⌊val b.mem sendRowPos⌋₊ = 1+flat j k := by
    change ⌊(1:ℚ)+num v "u"*num v "linear"+(k.val:ℚ)⌋₊ = _
    rw [u,f.same.num _ (by decide),c.linear]
    have eq : (1:ℚ)+j.val*linear X+k.val=↑(1+flat j k:ℕ) := by unfold flat;push_cast;ring
    rw [eq,Nat.floor_natCast]
  let y := record b (1+flat j k) (val b.mem sendRowArg)
  refine ⟨y,.put index rfl rfl rfl (store (h.cap (by decide)) (g.width (l,t)) entry),
    ⟨fr.write (by decide) _ _ _,?_,?_⟩,u⟩
  · unfold y;rw [wire_record,if_neg (by omega)];exact f.head
  intro t' lt
  unfold y;rw [wire_record]
  rcases Nat.lt_succ_iff_lt_or_eq.mp lt with e|e
  · rw [if_neg (fun w => e.ne (Nat.add_left_cancel w))];exact f.slots t' e
  have eq : t'=i := Fin.ext (e.trans pos.symm)
  rw [if_pos (congrArg (1+·) e),eq]
  unfold i;rw [Equiv.apply_symm_apply];exact entry

end FixedPoint.Online.Proof.Rational
