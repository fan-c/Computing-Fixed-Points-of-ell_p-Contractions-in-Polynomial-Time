import Machine.MTDivide

namespace FixedPoint.Binary

variable {I : Type} {u : I → Tree} {a b : I → ℕ} {p q : I → Bool} {w : I → Word}


def gcdRank (a b : ℕ) := if a = 0 then 0 else a.size+(b%a).size

theorem reduce_half (a b : ℕ) (t : 0 < a) (h : 0 < b) (l : b ≤ a) :
    (a % b).size < a.size := by
  have g : a % b ≤ a.div2 := by
    rw [Nat.div2_val]
    have e := Nat.mod_lt a h
    rw [Nat.mod_eq_sub_mod l]
    have f := Nat.mod_le (a-b) b
    rw [Nat.mod_eq_sub_mod l] at e
    omega
  have k := Nat.size_le_size g
  rw [size_half] at k
  have := Nat.size_pos.mpr t
  omega

theorem gcd_faster (a b : ℕ) (t : 0 < a) : gcdRank (b%a) a < gcdRank a b := by
  unfold gcdRank
  rw [if_neg t.ne']
  have g := Nat.size_pos.mpr t
  split
  · omega
  next h =>
    have := reduce_half a (b%a) t (Nat.pos_of_ne_zero h) (Nat.mod_lt b t).le
    omega

theorem Has.gcd (h : Has u a) (l : Has u b) : Has u (fun i => Nat.gcd (a i) (b i)) := by
  let pack := fun x : ℕ × ℕ => x
  let step := fun x : ℕ × ℕ => (x.2 % x.1,x.1)
  let space := fun x : ℕ × ℕ => 8 * max x.1.size x.2.size + 3
  have H := Has.ident pack
  refine iterate (fun i => (a i,b i)) pack (fun x => decide (0 < x.1)) (fun x => step x)
    (fun x => gcdRank x.1 x.2) space (fun x => Nat.gcd x.1 x.2) (h.pair l) ?_ ?_ ?_
    (fun x => gcd_faster _ _ (of_decide_eq_true x.property)) ?_ H.fst.pos
    (((H.snd.divide H.fst).snd.pair H.fst).reindex Subtype.val)
    (fun x => (Nat.gcd_rec x.val.1 x.val.2).symm) ?_
  · refine (h.sizeLow.add l.sizeLow).mono fun i => ?_
    have := Nat.size_le_size (Nat.mod_le (b i) (a i))
    dsimp only [gcdRank]
    split <;> omega
  · refine (((Low.const _ 8).mul (h.sizeLow.add l.sizeLow)).add (.const _ 3)).mono fun i => ?_
    dsimp only [space];omega
  · intro x
    have := mass_nat x.1
    have := mass_nat x.2
    simp only [pack,space,mass_prod]
    omega
  · intro x
    have := Nat.size_le_size (Nat.mod_le x.val.2 x.val.1)
    simp only [space,step]
    omega
  · refine (H.snd.reindex Subtype.val).congr fun i => ?_
    have e : i.val.1 = 0 := by simpa using i.property
    simp [e,pack]

end FixedPoint.Binary
