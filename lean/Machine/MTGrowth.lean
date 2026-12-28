import Machine.MTTransfer

namespace FixedPoint.Binary


/-- An absolute polynomial envelope, uniform in the index. -/
def Low {I : Type} (s f : I → ℕ) : Prop := ∃ e : ℕ, ∀ i, f i ≤ (s i + 2)^e

variable {I J : Type} {s f g : I → ℕ}

theorem Low.reindex (h : Low s f) (j : J → I) : Low (fun i => s (j i)) (fun i => f (j i)) := by
  obtain ⟨e,h⟩ := h
  exact ⟨e,fun i => h (j i)⟩

theorem Low.mono (h : Low s f) (l : ∀ i, g i ≤ f i) : Low s g := by
  obtain ⟨e,h⟩ := h
  exact ⟨e,fun i => (l i).trans (h i)⟩

theorem Low.ident (s : I → ℕ) : Low s s := ⟨1,fun i => by simp⟩
theorem Low.const (s : I → ℕ) (n : ℕ) : Low s (fun _ => n) :=
  ⟨n,fun i => (Nat.lt_two_pow_self (n:=n)).le.trans
    (Nat.pow_le_pow_left (by omega) n)⟩

theorem Low.mul (h : Low s f) (l : Low s g) : Low s (fun i => f i * g i) := by
  obtain ⟨e,h⟩ := h
  obtain ⟨d,l⟩ := l
  exact ⟨e+d,fun i => by rw [pow_add];exact Nat.mul_le_mul (h i) (l i)⟩

theorem Low.add (h : Low s f) (l : Low s g) : Low s (fun i => f i + g i) := by
  obtain ⟨e,h⟩ := h
  obtain ⟨d,l⟩ := l
  refine ⟨e+d+1,fun i => ?_⟩
  have a := (h i).trans (Nat.pow_le_pow_right (by omega : 0 < s i + 2) (Nat.le_add_right e d))
  have b := (l i).trans (Nat.pow_le_pow_right (by omega : 0 < s i + 2) (Nat.le_add_left d e))
  dsimp only
  rw [pow_succ,Nat.mul_add]
  omega

theorem Low.pow (h : Low s f) (n : ℕ) : Low s (fun i => f i ^ n) := by
  obtain ⟨e,h⟩ := h
  exact ⟨e*n,fun i => by rw [pow_mul];exact Nat.pow_le_pow_left (h i) n⟩

theorem Low.trans (h : Low s f) (l : Low f g) : Low s g := by
  obtain ⟨e,l⟩ := l
  exact ((h.add (.const s 2)).pow e).mono l

theorem Exec.lengthA {x s t l n} (h : Exec x s t l n) : t.a.length ≤ s.a.length + n := by
  induction h with
  | @act f s =>
    change (edit (f (heads s)).a s.a).length ≤ _
    cases (f (heads s)).a <;> simp [edit]
    omega
  | ask => simp
  | done => omega
  | _ => omega

end FixedPoint.Binary
