import Machine.MTGcd

namespace FixedPoint.Binary


/-- Two binary magnitudes, one identically zero. -/
instance : Form ℤ := ⟨fun x => form (x.toNat,(-x).toNat)⟩

variable {I : Type} {u : I → Tree} {a b : I → ℕ} {x y : I → ℤ}

theorem Has.zz (h : Has u x) : Has u (fun i => ((x i).toNat,(-(x i)).toNat)) := h.code
theorem Has.zAbs (h : Has u x) : Has u (fun i => (x i).natAbs) :=
  (h.zz.fst.add h.zz.snd).congr fun i => by omega

theorem Has.zNeg (h : Has u x) : Has u (fun i => - x i) := by
  apply (h.zz.snd.pair h.zz.fst).cast
  intro i
  change form _ = form ((-x i).toNat,(- -x i).toNat)
  rw [neg_neg]

theorem Has.zDiff (h : Has u a) (l : Has u b) : Has u (fun i => (a i : ℤ) - b i) := by
  apply ((h.sub l).pair (l.sub h)).cast
  intro i
  change form _ = form (((a i:ℤ)-b i).toNat,(-((a i:ℤ)-b i)).toNat)
  congr 2 <;> omega

theorem Has.zCast (h : Has u a) : Has u (fun i => (a i : ℤ)) :=
  (h.zDiff (.const _ 0)).congr fun i => by simp

theorem Has.zAdd (h : Has u x) (l : Has u y) : Has u (fun i => x i + y i) :=
  ((h.zz.fst.add l.zz.fst).zDiff (h.zz.snd.add l.zz.snd)).congr fun i => by omega

theorem Has.zMul (h : Has u x) (l : Has u y) : Has u (fun i => x i * y i) := by
  have t := (h.zz.fst.mul l.zz.fst).add (h.zz.snd.mul l.zz.snd)
  have v := (h.zz.fst.mul l.zz.snd).add (h.zz.snd.mul l.zz.fst)
  refine (t.zDiff v).congr fun i => ?_
  have e (z : ℤ) : z.toNat - ((-z).toNat:ℤ) = z := by omega
  conv => rhs;rw [← e (x i),← e (y i)]
  push_cast
  ring

theorem Has.zDiv (h : Has u x) (l : Has u b) : Has u (fun i => x i / (b i:ℤ)) := by
  have t := (h.zz.fst.divide l).fst.zCast
  have w := (((h.zz.snd.sub (.const _ 1)).divide l).fst.add (.const _ 1)).zCast.zNeg
  refine (((h.zz.snd.pos.and l.pos).ite w t)).congr fun i => ?_
  cases x i with
  | ofNat n =>
    simp only [Int.ofNat_eq_natCast,Int.toNat_of_nonpos (neg_nonpos.mpr (Int.natCast_nonneg n)),
      Nat.lt_irrefl,decide_false,Bool.false_and,Bool.false_eq_true,if_false,Int.toNat_natCast]
    rfl
  | negSucc n =>
    cases b i with
    | zero => simp
    | succ m =>
      rw [if_pos (by simp)]
      change -(((n+1-1)/(m+1)+1 : ℕ) : ℤ) = _
      rfl

end FixedPoint.Binary
