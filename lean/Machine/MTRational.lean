import Machine.MTInteger

namespace FixedPoint.Binary


instance : Form ℚ := ⟨fun z => form (z.num,z.den)⟩

variable {I : Type} {u : I → Tree} {a b : I → ℕ} {x : I → ℤ} {r s : I → ℚ}

theorem Has.rat (h : Has u r) : Has u (fun i => ((r i).num,(r i).den)) := h.code

theorem Has.qCast (h : Has u a) : Has u (fun i => (a i:ℚ)) := (h.zCast.pair (.const _ (1:ℕ))).code

theorem Has.make (h : Has u x) (l : Has u b) : Has u (fun i => mkRat (x i) (b i)) := by
  have g := l.gcd h.zAbs
  have m := l.zero.ite (.const _ (0:ℤ)) (h.zDiv g)
  have n := l.zero.ite (.const _ (1:ℕ)) (l.divide g).fst
  apply (m.pair n).cast
  intro i
  change form _ = form ((mkRat (x i) (b i)).num,(mkRat (x i) (b i)).den)
  simp [Rat.num_mkRat,Rat.den_mkRat]

theorem Has.qAdd (h : Has u r) (l : Has u s) : Has u (fun i => r i + s i) :=
  (((h.rat.fst.zMul l.rat.snd.zCast).zAdd (l.rat.fst.zMul h.rat.snd.zCast)).make
    (h.rat.snd.mul l.rat.snd)).congr fun _ => (Rat.add_def' _ _).symm

theorem Has.qNeg (h : Has u r) : Has u (fun i => - r i) :=
  (h.rat.fst.zNeg.pair h.rat.snd).code

theorem Has.qSub (h : Has u r) (l : Has u s) : Has u (fun i => r i - s i) :=
  (h.qAdd l.qNeg).congr fun _ => (sub_eq_add_neg _ _).symm

theorem Has.qMul (h : Has u r) (l : Has u s) : Has u (fun i => r i * s i) :=
  ((h.rat.fst.zMul l.rat.fst).make (h.rat.snd.mul l.rat.snd)).congr
    fun _ => (Rat.mul_def' _ _).symm

theorem Has.qInv (h : Has u r) : Has u (fun i => (r i)⁻¹) := by
  have n := h.rat.fst.zAbs
  have z := (h.rat.fst.zDiv n).zMul h.rat.snd.zCast
  have d := n.zero.ite (.const _ (1:ℕ)) n
  apply (z.pair d).cast
  intro i
  change form _ = form (((r i)⁻¹).num,((r i)⁻¹).den)
  simp [Rat.num_inv,Rat.den_inv,Int.sign_eq_ediv_natAbs]

theorem Has.qDiv (h : Has u r) (l : Has u s) : Has u (fun i => r i / s i) := h.qMul l.qInv

theorem Has.qFloor (h : Has u r) : Has u (fun i => ⌊r i⌋₊) := by
  refine (h.rat.fst.zDiv h.rat.snd).zz.fst.congr fun i => ?_
  rw [← Rat.floor_def']
  rfl

theorem Has.qCeil (h : Has u r) : Has u (fun i => ⌈r i⌉₊) := by
  refine (h.rat.fst.zNeg.zDiv h.rat.snd).zz.snd.congr fun i => ?_
  rw [← Rat.ceil_def']
  rfl

end FixedPoint.Binary
