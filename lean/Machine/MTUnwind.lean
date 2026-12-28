import Machine.MTBits

namespace FixedPoint.Binary

variable {I : Type} {u : I → Tree} {a b : I → ℕ} {p q : I → Bool} {w : I → Word}


@[simp] theorem mass_prod {A B : Type} [Form A] [Form B] (x : A × B) :
    mass x = mass x.1 + mass x.2 + 1 := Tree.fork_size _ _

theorem size_bit_le (p : Bool) (n : ℕ) : (Nat.bit p n).size ≤ n.size+1 := by
  by_cases e : Nat.bit p n = 0
  · rw [e,Nat.size_zero];omega
  exact (Nat.size_bit e).le

def unwind (w : Word) (n : ℕ) : ℕ := w.foldl (fun a b => Nat.bit b a) n

theorem Has.unwind (h : Has u w) (l : Has u a) :
    Has u (fun i => Binary.unwind (w i) (a i)) := by
  let step (x : Word × ℕ) := (x.1.tail,Nat.bit x.1.headI x.2)
  let space (x : Word × ℕ) := 4*(x.1.length+x.2.size)+3
  let on (x : Word × ℕ) := !x.1.isEmpty
  let pack := fun x : Word × ℕ => x
  have H := Has.ident pack
  refine iterate (fun i => (w i,a i)) pack on (fun x => step x) (fun x => x.1.length)
    space (fun x => Binary.unwind x.1 x.2) (h.pair l) h.lengthLow
    (((Low.const _ 4).mul (h.lengthLow.add l.sizeLow)).add (.const _ 3)) ?_ ?_ ?_
    H.fst.nonempty ?_ ?_ ?_
  · intro x
    simp only [pack,space,mass_prod]
    have := mass_nat x.2
    have := mass_word x.1
    omega
  · rintro ⟨⟨_|⟨b,w⟩,n⟩,hx⟩
    · contradiction
    simp [step]
  · rintro ⟨⟨_|⟨b,w⟩,n⟩,hx⟩
    · contradiction
    simp only [step,space,List.tail_cons,List.length_cons]
    have := size_bit_le ((b::w).headI) n
    omega
  · exact (H.fst.splitWord.snd.pair (H.fst.splitWord.fst.bit H.snd)).reindex Subtype.val
  · rintro ⟨⟨_|⟨b,w⟩,n⟩,hx⟩
    · contradiction
    rfl
  · refine (H.snd.reindex Subtype.val).congr ?_
    rintro ⟨⟨_|⟨b,w⟩,n⟩,hx⟩
    · rfl
    contradiction

end FixedPoint.Binary
