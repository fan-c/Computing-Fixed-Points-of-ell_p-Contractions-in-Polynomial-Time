import Machine.MTEval
import Machine.SimCost

namespace FixedPoint.Binary

open Online
variable {I : Type} {u : I → Tree} {a b : I → ℕ} {m : I → Mem} {x y : I → Key}
  {h : I → Heap} {z : I → List ℚ}


/-- Unary dimension accounts for the dimension term in the paper.
The reduced rational fields and the brackets are binary. -/
def inputFields (x : Input) := (List.replicate x.d false,x.p,x.eps,x.snap)

instance : Form Input := ⟨fun x => form (inputFields x)⟩

variable {v : I → Input}

theorem Has.input (p : Has u v) : Has u (fun i => inputFields (v i)) := p.code

theorem Has.dim (p : Has u v) : Has u (fun i => (v i).d) :=
  (p.input.fst.length false).congr fun _ => List.length_replicate

theorem Has.param (p : Has u v) : Has u (fun i => (v i).p) := p.input.snd.fst
theorem Has.tol (p : Has u v) : Has u (fun i => (v i).eps) := p.input.snd.snd.fst
theorem Has.snap (p : Has u v) : Has u (fun i => (v i).snap) := p.input.snd.snd.snd

theorem Has.inputSize (p : Has u v) : Has u (fun i => Online.inputSize (v i)) := by
  have d := (p.dim.add p.param.rat.fst.zAbs.log).add p.param.rat.snd.log
  exact ((d.add p.tol.rat.fst.zAbs.log).add p.tol.rat.snd.log).add (.const _ 11)

theorem Has.pow (h : Has u a) (k : ℕ) : Has u (fun i => a i ^ k) := by
  induction k with
  | zero => exact (Has.const _ (1:ℕ)).congr fun _ => (pow_zero _).symm
  | succ k ih => exact (ih.mul h).congr fun _ => (pow_succ _ _).symm

theorem Has.cap (p : Has u v) (k : ℕ) : Has u (fun i => Online.ceiling (v i) k) :=
  p.inputSize.pow (k+1)

theorem Has.inputLow (p : Has u v) : Low (width u) (fun i => Online.inputSize (v i)) := by
  have n := p.input.fst.lengthLow
  have a := (n.add p.param.rat.fst.zAbs.sizeLow).add p.param.rat.snd.sizeLow
  have b := ((a.add p.tol.rat.fst.zAbs.sizeLow).add p.tol.rat.snd.sizeLow).add (.const _ 11)
  refine b.mono fun i => ?_
  simp only [Online.inputSize,inputFields,List.length_replicate,log_run]
  omega

theorem Has.capLow (p : Has u v) (k : ℕ) : Low (width u) (fun i => Online.ceiling (v i) k) :=
  p.inputLow.pow (k+1)

theorem int_mass (z : ℤ) : mass z ≤ 8*z.natAbs.size+3 := by
  change mass (z.toNat,(-z).toNat) ≤ _
  rw [mass_pair]
  have := Nat.size_le_size (show z.toNat ≤ z.natAbs by omega)
  have := Nat.size_le_size (show (-z).toNat ≤ z.natAbs by omega)
  have := mass_nat z.toNat
  have := mass_nat (-z).toNat
  omega

theorem rat_mass (z : ℚ) :
    mass z ≤ 8*z.num.natAbs.log2 + 4*z.den.log2 + 17 := by
  change mass (z.num,z.den) ≤ _
  rw [mass_pair,log_run,log_run]
  have := int_mass z.num
  have := mass_nat z.den
  omega

theorem input_mass (x : Input) : mass x ≤ 8*inputSize x := by
  change mass (inputFields x) ≤ _
  have h := mass_word (List.replicate x.d false)
  rw [List.length_replicate] at h
  have := rat_mass x.p
  have := rat_mass x.eps
  have := mass_bool x.snap
  simp only [inputFields,mass_pair,inputSize]
  omega

end FixedPoint.Binary
