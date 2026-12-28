import Machine.MTALU

namespace FixedPoint.Binary

variable {I J A B : Type} [Form A] [Form B] {u : I → Tree} {f g : I → A} {p : I → Bool}

variable {xs : I → List A}


theorem Has.uncons (h : Has u xs) (a : A) :
    Has u (fun i => ((xs i).headD a,(xs i).tail)) := by
  apply h.nonempty.branch
  · have n : ∀ i : {i // (!(xs i).isEmpty) = true}, xs i.val ≠ [] :=
      fun i => by simpa using i.property
    refine ((h.reindex Subtype.val).split n).congr fun i => ?_
    suffices ∀ (l : List A) (h : l ≠ []), (l.head h,l.tail) = (l.headD a,l.tail) from this _ _
    rintro (_|⟨a,l⟩) e
    · contradiction
    · rfl
  · refine (Has.const _ (a,([] : List A))).congr fun i => ?_
    have e : xs i.val = [] := by simpa using i.property
    rw [e];rfl

theorem size_le_val (n : ℕ) : n.size ≤ n := Nat.size_le.mpr Nat.lt_two_pow_self

theorem log_run (n : ℕ) : n.log2 = n.size - 1 := by
  by_cases h : n = 0
  · rw [h,Nat.log2_zero,Nat.size_zero]
  have a := (Nat.log2_lt h).mpr (Nat.lt_size_self n)
  have b := Nat.size_le.mpr (Nat.lt_log2_self (n:=n))
  omega

theorem Has.length (h : Has u xs) (a : A) : Has u (fun i => (xs i).length) := by
  let pack := fun x : List A × ℕ => x
  let on := fun x : List A × ℕ => !x.1.isEmpty
  let step := fun x : List A × ℕ => (x.1.tail,x.2+1)
  let space := fun x : List A × ℕ => mass x.1 + 4*(x.1.length+x.2)+2
  let out := fun x : List A × ℕ => x.1.length+x.2
  have H := Has.ident pack
  have k : Has u (fun i => out (xs i,0)) := by
    refine iterate (fun i => (xs i,0)) pack on (fun x => step x) (fun x => x.1.length) space
      out (h.pair (.const _ 0)) h.lengthLow
      ((h.small.add ((Low.const _ 4).mul (h.lengthLow.add (.const _ 0)))).add (.const _ 2))
      ?_ ?_ ?_ H.fst.nonempty
      (((H.fst.uncons a).snd.pair (H.snd.add (.const _ 1))).reindex Subtype.val) ?_ ?_
    · intro x
      simp only [mass_prod,space,pack]
      have := mass_nat x.2
      have := size_le_val x.2
      omega
    · rintro ⟨⟨_|⟨b,w⟩,m⟩,hx⟩
      · contradiction
      simp [step]
    · rintro ⟨⟨_|⟨b,w⟩,m⟩,hx⟩
      · contradiction
      simp only [space,step,mass_cons,List.length_cons,List.tail_cons]
      omega
    · rintro ⟨⟨_|⟨b,w⟩,m⟩,hx⟩
      · contradiction
      simp only [out,step,List.length_cons,List.tail_cons]
      omega
    · refine (H.snd.reindex Subtype.val).congr ?_
      rintro ⟨⟨_|⟨b,w⟩,m⟩,hx⟩
      · simp [out,pack]
      contradiction
  exact k

theorem Has.log {n : I → ℕ} (h : Has u n) : Has u (fun i => (n i).log2) :=
  ((h.bits.length false).sub (.const _ 1)).congr fun i => by rw [Nat.size_eq_bits_len,log_run]

end FixedPoint.Binary
