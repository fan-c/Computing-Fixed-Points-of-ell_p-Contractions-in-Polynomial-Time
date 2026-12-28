import Machine.MTMultiply

namespace FixedPoint.Binary

variable {I J A B : Type} [Form A] [Form B] {u : I → Tree} {f g : I → A} {p : I → Bool}


theorem Has.rev {xs : I → List A} (h : Has u xs) : Has u (fun i => (xs i).reverse) := by
  let pack := fun x : List A × List A => x
  let on := fun x : List A × List A => !x.1.isEmpty
  have n (x : {x // on x = true}) : x.val.1 ≠ [] := by simpa [on] using x.property
  let step := fun x : {x // on x = true} => (x.val.1.tail,x.val.1.head (n x) :: x.val.2)
  let out := fun x : List A × List A => x.1.reverse ++ x.2
  have H := Has.ident pack
  have boot := h.pair (.const _ ([] : List A))
  have k : Has u (fun i => out (xs i,[])) := by
    refine iterate (fun i => (xs i,[])) pack on step (fun x => x.1.length) mass out boot
      h.lengthLow boot.small (fun _ => le_refl _) ?_ ?_ H.fst.nonempty ?_ ?_ ?_
    · rintro ⟨⟨_|⟨a,t⟩,l⟩,hx⟩
      · contradiction
      simp [step]
    · rintro ⟨⟨_|⟨a,t⟩,l⟩,hx⟩
      · contradiction
      simp only [step,List.tail_cons,List.head_cons,mass_pair,mass_cons]
      omega
    · have q := (H.fst.reindex Subtype.val).split n
      exact q.snd.pair (q.fst.cons (H.snd.reindex Subtype.val))
    · rintro ⟨⟨_|⟨a,t⟩,l⟩,hx⟩
      · contradiction
      simp [step,out]
    · refine (H.snd.reindex Subtype.val).congr ?_
      rintro ⟨⟨_|⟨a,t⟩,l⟩,hx⟩
      · rfl
      contradiction
  exact k.congr fun _ => List.append_nil _

theorem unwind_bits (n : ℕ) : unwind n.bits.reverse 0 = n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases e : n = 0
    · subst n;rw [Nat.zero_bits];rfl
    have k : n.div2 = 0 → n.bodd = true := by
      intro g
      have h := Nat.bodd_add_div2 n
      cases q : n.bodd
      · simp [g,q] at h
        omega
      · rfl
    have t := Nat.bits_append_bit n.div2 n.bodd k
    rw [Nat.bit_bodd_div2] at t
    rw [t,List.reverse_cons,unwind,List.foldl_append]
    change Nat.bit n.bodd (unwind n.div2.bits.reverse 0) = _
    rw [ih _ (Nat.binaryRec_decreasing e),Nat.bit_bodd_div2]

end FixedPoint.Binary
