import Machine.FnPerp

noncomputable section
namespace FixedPoint.Online.Proof.Rational
open Bits Cells Selection RatGame
variable {S : Type} {p : Env S} {a v u : Point S} {m n i j k w : ℕ}
  {b : Tariff.Size} {D : Band b} {x y r₀ : ℝ}


open Design Dialog Draft
variable {s : Shape r₀ y}

def chunkNames := ["1/wire","f"]

structure Chunk (s : Shape r₀ y) (a : Point S) (off : ℕ) (f : s.Key → ℝ) (i : ℕ) (v : Point S) : Prop where
  same : Same a v chunkNames
  old : ∀ j < off, wire v j = wire a j
  entries : ∀ k, keyPos s k < i → (wire v (off+keyPos s k):ℝ) = f k

theorem emitChunk {off : ℕ} {idx arg : E} (f : s.Key → ℝ)
    (count : ⌊val a.mem (r "S")⌋₊ = dim s) (room : dim s ≤ p.K)
    (length : w ≤ p.W) (width : ∀ k, Short w (f k))
    (read : ∀ k v, Same a v chunkNames → num v "f" = keyPos s k →
      val v.mem idx = ↑(off+keyPos s k) ∧ (val v.mem arg:ℝ) = f k) :
    ∃ v, Runs p (times "f" (r "S") (send idx arg)) a v ∧ Chunk s a off f (dim s) v := by
  have init : Chunk s a off f 0 a := ⟨.refl _,fun _ _ => rfl,by simp⟩
  refine iterate count room init ?_
  refine visitKey s (P:=fun i => ∀ u, Chunk s a off f i u → ∃ v, Runs p (send idx arg) (u.set "f" i) v ∧ Chunk s a off f (i+1) v) ?_
  intro k u g
  let b := u.set "f" (keyPos s k)
  have fr : Same a b chunkNames := g.same.set (by decide) _
  obtain ⟨pos,value⟩ := read k b fr rfl
  let v := record b (off+keyPos s k) (val b.mem arg)
  have fit : bitsOK p.W (val b.mem arg) := by apply fits _ length;rw [value];exact width k
  refine ⟨v,.put (by rw [pos,Nat.floor_natCast]) rfl rfl rfl fit,fr.write (by decide) _ _ _,?_,?_⟩
  · intro j h
    unfold v;rw [wire_record,if_neg (by omega)];exact g.old _ h
  intro i lt
  unfold v;rw [wire_record]
  rcases Nat.lt_succ_iff_lt_or_eq.mp lt with e|e
  · rw [if_neg (by omega)];exact g.entries _ e
  have eq : i=k := (digitsOf s).injective (Fin.ext (by rw [digitsOf_val,digitsOf_val,e]))
  subst i;rw [if_pos rfl];exact value

end FixedPoint.Online.Proof.Rational
