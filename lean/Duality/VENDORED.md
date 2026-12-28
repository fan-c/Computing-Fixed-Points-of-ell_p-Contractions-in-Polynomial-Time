# Vendored: Farkas' lemma from `madvorak/duality`

Source: https://github.com/madvorak/duality, commit `99e264cc44894ad5920465e1289924c2ab435160` (2026-02-26), files `Duality/Common.lean`, `Duality/FarkasBartl.lean` and `Duality/FarkasBasic.lean`. Authors: Martin Dvorak and Vladimir Kolmogorov. License: Apache-2.0 (copy in `LICENSE`). Paper: M. Dvorak and V. Kolmogorov, *Duality theory in linear optimization and its extensions: formally verified*, Annals of Formalized Mathematics 2 (2026), arXiv:2409.08119.

Used only by `PolyOracle.LP.solver_nonempty` in `Machine/SolverExists.lean`, through `equalityFarkas`.

Changes made in the port (upstream targets Lean 4.18.0; this project uses Lean 4.24.0 and Mathlib `f897ebc`):

- Order classes: `LinearOrderedDivisionRing R` became `[DivisionRing R] [LinearOrder R] [IsStrictOrderedRing R]`, `LinearOrderedAddCommGroup V` became `[AddCommGroup V] [LinearOrder V] [IsOrderedAddMonoid V]`, and `LinearOrderedField F` became `[Field F] [LinearOrder F] [IsStrictOrderedRing F]`. The class `LinearOrderedDivisionRing` and the instance `LinearOrderedField.toLinearOrderedDivisionRing` were removed.
- `have h : T` followed by a `·` block became `have h : T := by`, so `Mathlib.Tactic.Have` is not needed.
- `eq_of_le_of_le` became `eq_of_le_of_ge`, and `lt_add_one m` became `m.lt_add_one`.
- Imports: `Linters`, `Mathlib.Tactic.Have`, `Mathlib.Algebra.Order.Sum` and `Mathlib.Data.Matrix.ColumnRowPartitioned` were dropped. `Mathlib.LinearAlgebra.Matrix.DotProduct` became `Mathlib.Data.Matrix.Mul`, with a local copy of `dotProduct_eq`.
- `Common.lean` was trimmed to `or_of_neq`, `neq_of_iff_neg` and the notations `↓` and `.→`, which are now scoped to `Duality`. The notations `▀` and `finishit` are now local.
- `FarkasBasic.lean` keeps only `equalityFarkas`; the rest of the upstream file is omitted.
