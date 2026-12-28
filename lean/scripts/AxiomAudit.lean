import FixedPoint
import Machine
import Legacy
import Duality
import RationalLP
import RationalEAH

/-! Axiom audit. Collect the axioms used, transitively, by every declaration of the six
libraries of this folder, and fail unless they are among `propext`, `Classical.choice` and
`Quot.sound`. A `sorry` would appear as `sorryAx` and fail the audit. -/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let roots := [`FixedPoint, `Machine, `Legacy, `Duality, `RationalLP, `RationalEAH]
  let mut names : Array Name := #[]
  let mut theorems := 0
  for (nm, ci) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? nm then
      if roots.contains (env.header.moduleNames[idx.toNat]!).getRoot then
        names := names.push nm
        if ci matches .thmInfo _ then theorems := theorems + 1
  let (_, st) := ((names.forM fun n => CollectAxioms.collect n).run env).run {}
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let extra := st.axioms.filter (fun a => !allowed.contains a)
  unless extra.isEmpty do
    throwError m!"nonstandard axioms: {extra}"
  logInfo m!"{names.size} declarations ({theorems} theorems); axioms used: {st.axioms}"
