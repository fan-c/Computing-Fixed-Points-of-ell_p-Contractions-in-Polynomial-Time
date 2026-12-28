import Machine.FnTableEntry

noncomputable section
namespace FixedPoint.Online.Proof.Rational
open Bits Cells Selection RatGame
variable {S : Type} {p : Env S} {a v u : Point S} {m n i j k w : ℕ}
  {b : Tariff.Size} {D : Band b} {x y r₀ : ℝ}

def flat {m n : ℕ} (d : Fin m) (e : Fin n) := d.val*n+e.val

theorem flatLt {m n} (d : Fin m) (e : Fin n) : flat d e < m*n := by
  have h := preceding d.isLt e.isLt
  unfold flat;omega

theorem flatUnique {m n} {d j : Fin m} {e k : Fin n} (h : flat d e = flat j k) :
    d = j ∧ e = k := by
  obtain ⟨s,t⟩ := pairUnique e.isLt k.isLt h
  exact ⟨Fin.ext s,Fin.ext t⟩

theorem traverse {R : ℕ → Point S → Prop} {j e : String} {len next : E} {cmd : C}
    (count : ⌊val a.mem len⌋₊ = m) (js : m ≤ p.K) (es : n ≤ p.K) (start : R 0 a)
    (inner : ∀ d : Fin m, ∀ v, R (d.val*n) v → ⌊val (v.set j d.val).mem next⌋₊ = n)
    (step : ∀ (d : Fin m) (k : Fin n) (u : Point S), R (flat d k) u → num u j = d.val →
      ∃ v, Runs p cmd (u.set e k.val) v ∧ R (flat d k+1) v ∧ num v j = d.val)
    (index : ∀ (d : Fin m) (u : Point S), R (d.val*n) u → R (d.val*n) (u.set j d.val)) :
    ∃ v, Runs p (times j len (times e next cmd)) a v ∧ R (m*n) v := by
  apply iterate (R:=fun i => R (i*n)) count js (by simpa)
  intro i lt u g
  let d : Fin m := ⟨i,lt⟩
  let T (k : ℕ) (v : Point S) := R (i*n+k) v ∧ num v j = d.val
  have base : T 0 (u.set j i) := ⟨index d u g,by rw [Init.read_set,if_pos rfl]⟩
  have go k (hk : k<n) v (h : T k v) :
      ∃ z, Runs p cmd (v.set e k) z ∧ T (k+1) z :=
    step d ⟨k,hk⟩ v h.1 h.2
  obtain ⟨v,run,ok,_⟩ := iterate (s:=e) (R:=T) (inner d u g) es base go
  rw [Nat.succ_mul];exact ⟨v,run,ok⟩

end FixedPoint.Online.Proof.Rational
