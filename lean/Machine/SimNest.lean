import Machine.SimSite

namespace FixedPoint.Online.Proof.Walk
open Cells
variable {S : Type} {p : Env S} {a : Point S} {c : C} {d n : ℕ}

def nest (c : C) := times "moveCoord" (r "d") (times "direction" 2 (times "source" (r "size") c))

/-- The three live counters enumerate exactly the candidate slots
in coordinate, sign, source order. No padded queries are issued. -/
theorem nested {R : ℕ → Heap → Prop}
    (lim : d ≤ p.K) (two : 2 ≤ p.K) (len : n ≤ p.K)
    (h : R 0 a.mem.heap)
    (shape : ∀ b : Point S, ∀ l, R l b.mem.heap → num b "d" = d ∧ num b "size" = n)
    (index : ∀ (v : Point S) l j, R l v.mem.heap → ∀ s, s = "moveCoord" ∨ s = "direction" →
      R l (v.set s (j:ℕ)).mem.heap)
    (visit : ∀ (i j k : ℕ), i < d → j < 2 → k < n → ∀ b : Point S,
      num b "moveCoord" = i → num b "direction" = j → R ((i*2+j)*n+k) b.mem.heap →
      ∃ u, Runs p c (b.set "source" k) u ∧
        R ((i*2+j)*n+(k+1)) u.mem.heap ∧ num u "moveCoord" = i ∧ num u "direction" = j) :
    ∃ b, Runs p (nest c) a b ∧ R (d*2*n) b.mem.heap := by
  let I (i : ℕ) (v : Point S) := R (i*2*n) v.mem.heap
  have dim : ⌊val a.mem (r "d")⌋₊ = d := by rw [reg,(shape _ _ h).1,Nat.floor_natCast]
  refine iterate (R:=I) dim lim (by simpa [I] using h) ?_
  intro i hi b hb
  let J (j : ℕ) (v : Point S) :=
    R ((i*2+j)*n) v.mem.heap ∧ num v "moveCoord" = i
  have init : J 0 (b.set "moveCoord" i) := ⟨index b _ i hb _ (.inl rfl),rfl⟩
  have turn (j : ℕ) (hj : j < 2) (v : Point S) (hv : J j v) :
      ∃ u, Runs p (times "source" (r "size") c) (v.set "direction" j) u ∧ J (j+1) u := by
    have length : ⌊val (v.set "direction" j).mem (r "size")⌋₊ = n := by
      change ⌊num v "size"⌋₊ = _
      rw [(shape _ _ hv.1).2,Nat.floor_natCast]
    let K (k : ℕ) (y : Point S) := R ((i*2+j)*n+k) y.mem.heap ∧
      num y "moveCoord" = i ∧ num y "direction" = j
    have first : K 0 (v.set "direction" j) := ⟨index v _ j hv.1 _ (.inr rfl),hv.2,rfl⟩
    have tick (k) (hk : k < n) (y) (hy : K k y) :=
      visit i j k hi hj hk y hy.2.1 hy.2.2 hy.1
    obtain ⟨u,run,ok,m,_⟩ := iterate (R:=K) length len first tick
    exact ⟨u,run,by unfold J;rw [← Nat.add_assoc,Nat.succ_mul];exact ⟨ok,m⟩⟩
  obtain ⟨v,run,ok,_⟩ := iterate (R:=J) (a:=b.set "moveCoord" i) (n:=2) (e:=2) rfl two init turn
  exact ⟨v,run,by unfold I;rw [Nat.succ_mul];exact ok⟩

end FixedPoint.Online.Proof.Walk
