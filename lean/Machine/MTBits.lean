import Machine.MTIterate
import Mathlib.Data.Nat.Size

namespace FixedPoint.Binary


instance : Form ℕ := ⟨fun n => form n.bits⟩

variable {I : Type} {u : I → Tree} {a b : I → ℕ} {p q : I → Bool} {w : I → Word}

theorem Has.bits (h : Has u a) : Has u (fun i => (a i).bits) := h.code
theorem Has.ofBits (h : Has u (fun i => (a i).bits)) : Has u a := h.code

theorem mass_bits (n : ℕ) : mass n = mass n.bits := rfl

theorem mass_word (x : Word) : mass x ≤ 4*x.length+1 :=
  mass_list 3 _ fun a _ => mass_bool a

theorem mass_nat (n : ℕ) : mass n ≤ 4*n.size+1 := by
  rw [mass_bits,← Nat.size_eq_bits_len];exact mass_word _

theorem size_mass (n : ℕ) : n.size ≤ mass n := by
  rw [← Nat.size_eq_bits_len];exact length_mass _

theorem Has.sizeLow (h : Has u a) : Low (width u) (fun i => (a i).size) :=
  h.small.mono fun _ => size_mass _

theorem size_half (n : ℕ) : n.div2.size = n.size - 1 := by
  rw [← Nat.size_eq_bits_len,← Nat.size_eq_bits_len,Nat.div2_bits_eq_tail,List.length_tail]

theorem Has.pos (h : Has u a) : Has u (fun i => decide (0 < a i)) := by
  refine h.bits.nonempty.congr fun i => ?_
  apply Bool.eq_iff_iff.mpr
  simp [Nat.pos_iff_ne_zero]
  rw [← List.length_eq_zero_iff,Nat.size_eq_bits_len,Nat.size_eq_zero]

theorem Has.zero (h : Has u a) : Has u (fun i => decide (a i = 0)) :=
  h.pos.not.congr fun i => by simp [Nat.pos_iff_ne_zero]

theorem Has.splitWord (h : Has u w) :
    Has u (fun i => ((w i).headI,(w i).tail)) := by
  apply h.nonempty.branch
  · have n : ∀ i : {i // (!(w i).isEmpty) = true}, w i.val ≠ [] := fun i => by
      have := i.property
      simp_all
    exact ((h.reindex Subtype.val).split n).congr fun i => by
      suffices ∀ (l : Word) (h : l ≠ []), (l.head h,l.tail) = (l.headI,l.tail) from this _ _
      rintro (_|⟨a,l⟩) e
      · contradiction
      · rfl
  · refine (Has.const _ (false,([] : Word))).congr fun i => ?_
    have e : w i.val = [] := by simpa using i.property
    rw [e];rfl

theorem Has.odd (h : Has u a) : Has u (fun i => (a i).bodd) :=
  h.bits.splitWord.fst.congr fun _ => (Nat.bodd_eq_bits_head _).symm
theorem Has.half (h : Has u a) : Has u (fun i => (a i).div2) :=
  Has.ofBits (h.bits.splitWord.snd.congr fun _ => (Nat.div2_bits_eq_tail _).symm)
theorem Has.or (h : Has u p) (l : Has u q) :
    Has u (fun i => p i || q i) :=
  (h.ite (.const _ true) l).congr fun i => by cases p i <;> rfl

theorem Has.bit (h : Has u p) (l : Has u a) : Has u (fun i => Nat.bit (p i) (a i)) := by
  refine Has.ofBits (((h.or l.pos).ite (h.cons l.bits) (.const _ [])).congr fun i => ?_)
  by_cases e : a i = 0
  · rw [e];cases p i <;> simp [Nat.zero_bits,Nat.bits_append_bit, Nat.bit_false_zero]
  rw [if_pos (by simp [Nat.pos_of_ne_zero e]),Nat.bits_append_bit _ _ (fun k => (e k).elim)]

theorem Has.truth {A : Type} [Form A] {r : I → Bool} (f : Bool → Bool → Bool → A)
    (h : Has u p) (l : Has u q) (t : Has u r) : Has u (fun i => f (p i) (q i) (r i)) := by
  let one (x y : Bool) := t.ite (.const _ (f x y true)) (.const _ (f x y false))
  refine (h.ite (l.ite (one true true) (one true false))
    (l.ite (one false true) (one false false))).congr fun i => ?_
  cases p i <;> cases q i <;> cases r i <;> rfl

end FixedPoint.Binary
