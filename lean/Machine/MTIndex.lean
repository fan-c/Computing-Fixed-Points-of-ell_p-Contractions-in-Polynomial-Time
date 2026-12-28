import Machine.MTLists

namespace FixedPoint.Binary

variable {I J A B : Type} [Form A] [Form B] {u : I → Tree} {f g : I → A} {p : I → Bool}


/-- A failed reply lookup takes at most the length of the list,
even if the binary index is very large. -/
theorem Has.index {xs : I → List A} {n : I → ℕ} (h : Has u xs) (l : Has u n) (a : A) :
    Has u (fun i => (xs i)[n i]?.getD a) := by
  let pack := fun x : List A × ℕ => x
  let on := fun x : List A × ℕ => !x.1.isEmpty && decide (0 < x.2)
  let step := fun x : List A × ℕ => (x.1.tail,x.2-1)
  let space := fun x : List A × ℕ => mass x.1 + 4*x.2.size+2
  let out := fun x : List A × ℕ => x.1[x.2]?.getD a
  have H := Has.ident pack
  have R := H.fst.uncons a
  refine iterate (fun i => (xs i,n i)) pack on (fun x => step x) (fun x => x.1.length) space out
    (h.pair l) h.lengthLow ((h.small.add ((Low.const _ 4).mul l.sizeLow)).add (.const _ 2))
    ?_ ?_ ?_ (H.fst.nonempty.and H.snd.pos)
    ((R.snd.pair (H.snd.sub (.const _ 1))).reindex Subtype.val) ?_ ?_
  · intro x
    simp only [mass_prod,pack,space]
    have := mass_nat x.2
    omega
  · rintro ⟨⟨_|⟨b,w⟩,m⟩,hx⟩
    · contradiction
    simp [step]
  · rintro ⟨⟨_|⟨b,w⟩,m⟩,hx⟩
    · contradiction
    simp only [space,step,mass_cons,List.tail_cons]
    have := Nat.size_le_size (Nat.sub_le m 1)
    omega
  · rintro ⟨⟨_|⟨b,w⟩,_|m⟩,hx⟩ <;> first | rfl | simp [on] at hx
  · refine (R.fst.reindex Subtype.val).congr ?_
    rintro ⟨⟨_|⟨b,w⟩,_|m⟩,hx⟩ <;> first | rfl | simp [on] at hx

def keyCode (s : String) := Encodable.encode (s.toList.map Char.toNat)
theorem keyCode_inj : Function.Injective keyCode := by
  intro s t e
  have h := Encodable.encode_injective e
  have c : Function.Injective Char.toNat := fun _ _ e => Char.ext (UInt32.toNat_inj.1 e)
  exact String.ext (List.map_injective_iff.mpr c h)

end FixedPoint.Binary
