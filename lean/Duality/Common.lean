import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Group.Defs

/-! Vendored from `madvorak/duality` (Apache-2.0), trimmed to the items used by
`Duality.FarkasBartl`, `Duality.FarkasBasic` and `Machine.SolverExists`. The two notations
are scoped to `Duality`. See `Duality/VENDORED.md`. -/

section logic_with_neq
variable {P Q : Prop}

lemma or_of_neq (hpq : P ≠ Q) : P ∨ Q := by
  tauto

lemma neq_of_iff_neg (hpq : P ↔ ¬Q) : P ≠ Q := by
  tauto

end logic_with_neq

namespace Duality

/-- Writing `↓t` is slightly more general than writing `Function.const _ t`. -/
scoped notation:max "↓"t:arg => (fun _ => t)

/-- The left-to-right direction of `↔`. -/
scoped postfix:max ".→" => Iff.mp

end Duality
