import Machine.MTLong

namespace FixedPoint.Binary

variable {I : Type} {u : I → Tree} {a b : I → ℕ} {p q : I → Bool} {w : I → Word}


theorem Has.longStep {c : I → Column} (h : Has u c) : Has u (fun i => Binary.longStep (c i)) := by
  have d := h.fst
  have w := h.snd.fst.splitWord
  have t := w.fst.bit h.snd.snd.snd
  have g := d.le t
  refine (d.pair (w.snd.pair ((g.bit h.snd.snd.fst).pair (g.ite (t.sub d) t)))).congr
    fun i => ?_
  simp [Binary.longStep]

theorem Has.dividePos (h : Has u a) (l : Has u b) (pos : ∀ i, 0 < b i) :
    Has u (fun i => (a i / b i,a i % b i)) := by
  let init := fun i => (⟨(b i,(a i).bits.reverse,0,0),pos i⟩ : LongState)
  let pack := fun x : LongState => x.val
  let on := fun x : LongState => !x.val.2.1.isEmpty
  let step := fun x : {x // on x = true} => (⟨Binary.longStep x.val.val,long_ok x.val⟩ : LongState)
  have n (x : {x // on x = true}) : x.val.val.2.1 ≠ [] := by simpa [on] using x.property
  have H := Has.ident pack
  have W := h.bits.rev
  have k : Low (width u) (fun i => longSpace (pack (init i))) := by
    simp only [init,pack,longSpace,Nat.size_zero]
    exact ((Low.const _ 8).mul ((l.sizeLow.add W.lengthLow).add (.const _ 0))).add (.const _ 7)
  have run : Has u (fun i => longOut (pack (init i))) := by
    refine iterate init pack on step (fun x => x.val.2.1.length)
      (fun x => longSpace x.val) (fun x => longOut x.val)
      (l.pair (W.pair (.const _ (0,0)))) W.lengthLow k long_fits ?_
      (fun x => long_smaller _ (n x)) H.snd.fst.nonempty (H.longStep.reindex Subtype.val) ?_ ?_
    · intro x
      have := List.length_pos_iff.mpr (n x)
      simp only [step,Binary.longStep,List.length_tail];omega
    · intro x
      simp only [step,longOut,long_stable _ (n x)]
      rfl
    · refine (H.snd.snd.reindex Subtype.val).congr ?_
      rintro ⟨⟨⟨d,_|⟨b,w⟩,q,r⟩,k⟩,hx⟩
      · exact (long_end d q r k).symm
      contradiction
  exact run.congr fun _ => by simp [longOut,pack,init,readAll,accum,unwind_bits]

theorem Has.divide (h : Has u a) (l : Has u b) : Has u (fun i => (a i / b i,a i % b i)) := by
  apply l.pos.branch
  · exact (h.reindex Subtype.val).dividePos (l.reindex Subtype.val)
      (fun i => of_decide_eq_true i.property)
  · refine ((Has.const _ (0:ℕ)).pair (h.reindex Subtype.val)).congr fun i => ?_
    have e : b i.val = 0 := by simpa using i.property
    simp [e]

end FixedPoint.Binary
