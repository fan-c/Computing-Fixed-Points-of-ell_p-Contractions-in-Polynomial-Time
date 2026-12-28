import Machine.MTCarry

namespace FixedPoint.Binary

variable {I : Type} {u : I → Tree} {a b : I → ℕ} {p q : I → Bool} {w : I → Word}


theorem Has.natBit (h : Has u p) : Has u (fun i => (p i).toNat) :=
  (h.ite (.const _ (1:ℕ)) (.const _ 0)).congr fun i => by cases p i <;> rfl

theorem Has.ripple (s : Bool) (h : Has u a) (l : Has u b) :
    Has u (fun i => addOut s (a i,b i,false,[])) := by
  let pack := fun x : Adder => x
  let on (x : Adder) := decide (0 < x.1) || decide (0 < x.2.1)
  let rank (x : Adder) := x.1.size+x.2.1.size
  let space (x : Adder) := 4*(rank x+x.2.2.2.length)+9
  have H := Has.ident pack
  have A := H.fst
  have B := H.snd.fst
  have C := H.snd.snd.fst
  have W := H.snd.snd.snd
  have v := h.sizeLow.add l.sizeLow
  have faster (x : Adder) (hx : on x = true) : rank (addStep s x) < rank x := by
    simp only [rank,addStep,size_half]
    have t : 0 < x.1.size ∨ 0 < x.2.1.size := by simpa [on,Nat.size_pos] using hx
    omega
  refine iterate (fun i => (a i,b i,false,([] : Word))) pack on (fun x => addStep s x)
    rank space (addOut s) (h.pair (l.pair (.const _ (false,([] : Word))))) v
    (((Low.const _ 4).mul (v.add (.const _ 0))).add (.const _ 9))
    add_fits (fun x => faster _ x.property) ?_ (A.pos.or B.pos) ?_
    (fun x => add_stable s x) ?_
  · rintro ⟨x,hx⟩
    have f := faster x hx
    simp only [space,rank,addStep,List.length_cons] at *
    omega
  · exact (A.half.pair (B.half.pair ((Has.truth (carry s) A.odd B.odd C).pair
      ((Has.truth digit A.odd B.odd C).cons W)))).reindex Subtype.val
  · refine (((Has.const _ s).and C).ite (.const _ 0) (W.unwind C.natBit)
      |>.reindex Subtype.val).congr ?_
    rintro ⟨⟨x,y,c,t⟩,hx⟩
    simp [on] at hx
    obtain ⟨rfl,rfl⟩ := hx
    exact (add_end s c t).symm

theorem Has.add (h : Has u a) (l : Has u b) : Has u (fun i => a i + b i) := by
  refine (h.ripple false l).congr fun i => ?_
  simp [addOut,total,appZ,Binary.unwind]
  split <;> omega

theorem Has.sub (h : Has u a) (l : Has u b) : Has u (fun i => a i - b i) := by
  refine (h.ripple true l).congr fun i => ?_
  simp [addOut,total,appZ,Binary.unwind]
  omega

theorem Has.le (h : Has u a) (l : Has u b) : Has u (fun i => decide (a i ≤ b i)) :=
  (h.sub l).zero.congr fun _ => by simp [Nat.sub_eq_zero_iff_le]

theorem Has.eq (h : Has u a) (l : Has u b) : Has u (fun i => decide (a i = b i)) :=
  ((h.le l).and (l.le h)).congr fun _ => by simp [le_antisymm_iff]

end FixedPoint.Binary
