# Lean formalization: fixed points of ℓp-contractions in polynomial time

This folder contains a Lean 4 formalization of polynomial-time algorithms that compute approximate fixed points of ℓp-non-expansive maps of the cube [0,1]^d, for p = 1 and for every fixed rational p > 1. It accompanies the ℓ1 paper ([arXiv:2612.23939](https://arxiv.org/abs/2612.23939), [`../ell_1.pdf`](../ell_1.pdf)) and the ℓp draft ([`../ell_p.pdf`](../ell_p.pdf)) by Fan Chen and Constantinos Daskalakis.

## What is formalized

Lean verifies finite-precision versions of the drafts' algorithms, executed by a four-tape binary oracle Turing machine:

- p = 1: continuous exponential weights over each coordinate, with the concentrated homotopy (`ExponentialWeights` and `Homotopy` in the ℓ1 paper);
- p > 1: multiplicative weights, with the inner and outer ellipsoid-against-hope games (`MultiplicativeWeights` in the ℓp draft).

The machine uses exact rational arithmetic. It evaluates the map through an oracle that rounds each reply to a dyadic grid, and it solves linear programs through an exact LP oracle. **[`docs/algorithm.pdf`](docs/algorithm.pdf)** (source [`docs/algorithm.tex`](docs/algorithm.tex)) is a standalone specification of these algorithms in the drafts' notation, with the precise statements proved here. The specification departs from the drafts by rational parameter choices and roundings, for example:

- a margin with exponent ⌈p⌉;
- a polynomial stand-in for |u|^(p−1) at non-integer p;
- a half-integer rank coefficient at p = 1;
- rewards rounded to multiples of 1/(64d).

It also notes where the machines make choices that the drafts leave open or make differently: a fixed deletion rule selects the basic optimal law of each LP, the LP for p = 1 omits the constant −2d from its objective, the p = 1 machine queries every support point before returning the first that passes, and the coarse cells for p > 1 are indexed by addresses instead of being bisected into exactly n_C intervals. None of these changes the guarantees. The theorems themselves constrain only the output and the costs, not the sequence of oracle requests.

## Main results

The two machine theorems are in [`Machine/RSResults.lean`](Machine/RSResults.lean), in namespace `FixedPoint.Binary`:

```lean
theorem signedLP :
    ∃ k₀, ∀ k, k₀ ≤ k → ∃ (M : Machine) (c d : ℕ),
      ∀ (x : Input) [NeZero x.d] (P : One.Input (Fin x.d)),
      x.p = 1 → (x.eps:ℝ) = P.ε →
      ∀ (L : Solver) (q : Query), Rounds P.F q →
      ∃ y, Certified k c d M x (service L q) origin y ∧ y.length = x.d ∧
        InCube (Check.vector x.d y) ∧
        One.dist₁ (P.F (Check.vector x.d y)) (Check.vector x.d y) ≤ P.ε

theorem finiteLP (v : ℚ) :
    ∃ k₀, ∀ k, k₀ ≤ k → ∃ (M : Machine) (c d : ℕ),
      ∀ (x : Input) [NeZero x.d] (P : Problem (Fin x.d)),
      x.p = v → (x.p:ℝ) = P.p → (x.eps:ℝ) = P.ε →
      ∀ (L : Solver) (q : Query), Rounds P.F₀ q →
      ∃ y, Certified k c d M x (service L q) origin y ∧ y.length = x.d ∧
        InCube (Check.vector x.d y) ∧
        dp P.p (P.F₀ (Check.vector x.d y)) (Check.vector x.d y) ≤ P.ε
```

[`Machine/SolverExists.lean`](Machine/SolverExists.lean) proves that the LP oracle they quantify over exists, so neither theorem is vacuous:

```lean
theorem PolyOracle.LP.solver_nonempty : Nonempty PolyOracle.LP.Solver
```

How to read the statements:

- **Inputs and maps.** `x : Online.Input` is the machine input: the dimension `x.d` (written in unary), the rational exponent `x.p` and tolerance `x.eps`, and a flag `x.snap` that also rounds the points sent to the map. `P : One.Input` (p = 1) and `P : Problem` (p > 1) package a self-map of the cube that is non-expansive in ℓ1, respectively ℓp, with 0 < ε ≤ 1; in `Problem` the original map is `F₀`. `dp p` is the ℓp distance, `One.dist₁` the ℓ1 distance, and `InCube` means membership in [0,1]^d.
- **Machine.** `Machine` ([`Machine/MTGraph.lean`](Machine/MTGraph.lean)) has finitely many states and four tapes over {0, 1, blank}. A local transition writes one symbol on each tape and moves each head by at most one cell. The only other action replaces a request on tape B by the reply of the service.
- **Service.** `service L q` ([`Machine/RSPorts.lean`](Machine/RSPorts.lean)) answers six ports: map queries through `q`, basic optimal solutions through the LP oracle `L`, and the outer and inner ellipsoid-against-hope sessions of [`RationalEAH`](RationalEAH.lean), which also call `L`. `Rounds F q` says that `q b z` is F(z) rounded coordinatewise to the nearest multiple of 2^(−b), with ties rounded down, at every rational point z of the cube. `Solver` ([`RationalLP/Faces.lean`](RationalLP/Faces.lean)) returns exact optimal values and rational optimal solutions of linear programs over a face of the simplex, or reports infeasibility.
- **Running time.** `Certified k c d M x o b y` ([`Machine/MTLowering.lean`](Machine/MTLowering.lean)) says that `M`, run on the code of `x` against the service `o` from state `b`, halts with output `y`. It makes a number of exchanges with the service that is polynomial in the input size, its exchanges are those of the controller `Online.run`, and it makes at most (|code x| + 2)^d local transitions. Here `d` is a time exponent, not the dimension.
- **Quantifiers.** The machine `M` and the constants `c`, `d` are fixed before the input, the map, the LP oracle and the query function. For p > 1 they depend on p. The parameter `k` is a cutoff, and any `k ≥ k₀` works.

**Scope.** Local transitions count the machine's own work. Work inside the service, namely the LP solves and the ellipsoid sessions, is not counted. The LP oracle is exact, as in the drafts' model of computation; solving rational LPs in polynomial time is a standard external result. Lean checks the correctness of the ellipsoid sessions, their call counts and their bit widths; their bit cost is argued on paper in [`docs/notes/RATIONAL-SERVICE.md`](docs/notes/RATIONAL-SERVICE.md#bit-implementation).

The rational algorithms are also verified in an arithmetic model like the drafts', with explicit counts of map evaluations, LP solves and LP sizes: see `FixedPoint.Review.solution_source` in [`FixedPoint/OpSource.lean`](FixedPoint/OpSource.lean).

## Layout

| Path | Contents |
| --- | --- |
| `FixedPoint/` | The rational algorithms, their correctness proofs and resource accounting. Default target. |
| `RationalLP/`, `RationalEAH/` | The exact LP interface and the rational ellipsoid-against-hope sessions. Default targets. |
| `Machine/` | The four-tape machine, the compiled controllers, the service, and the three results above. |
| `Legacy/` | Earlier controllers and interfaces, kept for reference. |
| `Duality/` | Farkas' lemma, vendored from `madvorak/duality`; see [`Duality/VENDORED.md`](Duality/VENDORED.md). |
| `docs/` | [`algorithm.pdf`](docs/algorithm.pdf) and its source; development notes in [`docs/notes/`](docs/notes/README.md). |
| `scripts/` | `Headlines.lean` prints the main statements and the definitions they use; `AxiomAudit.lean` checks the axioms of every declaration. |
| `examples/` | Symbolic checks on the reflection F(x) = 1 − x, runs of the tape interpreter and of the machine's transition tables, and regression tests. |

## Building and checking

You need [elan](https://github.com/leanprover/elan). The toolchain (Lean 4.24.0) and Mathlib are pinned in `lean-toolchain` and `lake-manifest.json`. From this folder:

```sh
lake exe cache get   # download the prebuilt Mathlib
lake build           # FixedPoint, RationalLP and RationalEAH
lake build Machine   # the machine theorems; also builds Duality
sh check.sh          # all libraries, the main statements, the axiom audit and the examples
```

The default target exposes the rational algorithms only. To use the machine theorems from another project, `import Machine`.

`scripts/AxiomAudit.lean` fails unless every declaration in the six libraries depends only on the axioms `propext`, `Classical.choice` and `Quot.sound`. It currently covers 21,654 declarations. The libraries contain no `sorry`, no `native_decide` and no axiom declarations.

## Credits

The Lean formalization was developed with GPT Astra 6.3, with additional assistance from Claude Opus 5.5. `Duality/` contains code by Martin Dvorak and Vladimir Kolmogorov from [`madvorak/duality`](https://github.com/madvorak/duality), adapted as described in [`Duality/VENDORED.md`](Duality/VENDORED.md).

## License

Apache License 2.0; see [`LICENSE`](LICENSE). The vendored files in `Duality/` keep their own Apache 2.0 notice.
