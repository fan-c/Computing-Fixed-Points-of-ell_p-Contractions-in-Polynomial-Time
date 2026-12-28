# Approximate fixed points in finite ℓp, Lean 4.24.0

## Layout (2026-12-28)

| Library | Contents | Build |
| --- | --- | --- |
| `FixedPoint` (default, 230 modules) | The rational algorithm and its resource accounting: `Review.solution_source`, `Review.source_spec`, `One.Paper.headline`, `RatGame.Design.headline` and the bit-size results in `OpBits`, `OpHeights`, `OpColumns` and `OpAdapter`. | `lake build` |
| `RationalLP`, `RationalEAH` (default) | Standalone exact LP and ellipsoid-against-hope services. | `lake build` |
| `Machine` (387 modules) | The four-tape machine theorems `Binary.signedLP` and `Binary.finiteLP` (`Machine/RSResults.lean`), and `PolyOracle.LP.solver_nonempty` (`Machine/SolverExists.lean`): the LP oracle they quantify over exists. | `lake build Machine` |
| `Legacy` (24 modules) | Earlier controllers: `approximate`, `RealRun`, register and tape replays. | `lake build Legacy` |
| `Duality` | Farkas' lemma vendored from `madvorak/duality`; see `Duality/VENDORED.md`. | built with `Machine` |

Declaration names are unchanged; only module paths moved (`FixedPoint/X.lean` to `Machine/X.lean` or `Legacy/X.lean`). The sections below predate this layout. `audit.py` pins the old layout and the deleted snapshot archives, so the last step of `check.sh` fails until it is updated.

## Current entry points

[The rational LP and EAH libraries](RATIONAL-SERVICE.md) build independently of the fixed-point project. [signedLP and finiteLP](../../Machine/RSResults.lean) specialize the [four-tape controller](BINARY-MACHINE.md) to an ordinary rational LP solver and the prescribed rounded map. Both prove return and the original residual guarantee. The exact LP polynomial-time theorem and the bit implementation of private service operations are described in the [implementation argument](RATIONAL-SERVICE.md#bit-implementation). The latter uses Lean-checked accuracy, growth, width and count bounds.

Run `sh check-services.sh` for independent builds, or `sh check.sh` for the full integration. The [validation report](validation/audit.log) and [archive pins](validation/archives.sha256) identify this checkout. All sections below record earlier checkpoints. Their lists of outstanding work describe the corresponding historical stage.

## Signed completion and outer game

[signedComplete](../../Machine/NumSigned.lean) proves service-only completion and the original residual bound for the signed controller. For fixed finite $p>1$, Lean verifies [setup](../../Machine/FnBoot.lean), [partitionDone](../../Machine/FnPartitionDone.lean), [outerData](../../Machine/FnOuterData.lean), [signs](../../Machine/FnSpinSearch.lean) and [scan](../../Machine/FnPick.lean) on the actual controller. [SIMULATION.md](SIMULATION.md) identifies the remaining inner game, outer row assembly and weight update obligations for `Games.LocalGame`. The binary transition refinement and backend running times remain separate. Older sections below describe earlier checkpoints.

## Online generation

[The current status and proof map](ONLINE.md) cover the explicit signed and finite programs, binary arithmetic generation and the [answer theorems](../../Machine/OnlineResults.lean). The controller uses past replies only. It proves a polynomial dispatch bound and checks returned points against a saved map exchange. Legal-play progress is open. A run can still stop without an answer. [Simulation and reaches](../../Machine/OnlineProgress.lean) specify the missing local invariant. A complete bit-level Turing theorem would also require the remaining lowering and service bounds. No numerical rule changed in this step. The previous snapshot is in `tape-c56ae35.tar.gz`.

## Previous binary replay

See [the machine theorem and remaining uniformity obligation](MACHINE.md). The [two replay theorems](../../Legacy/TMResults.lean) lower the signed and finite controllers of the bit-cost checkpoint to closed binary instruction streams, replay them with [an executable interpreter](../../Machine/TMBinary.lean), and recover the answer from bit offsets. The programs and oracle records in these statements depend on the particular run. That checkpoint left online generation and the full bit-level arithmetic simulation open. No numerical rule changed. The prior checkpoint is preserved in `bits-c56ae35.tar.gz`.

## Binary cost and minimal numerical changes

See [the short theorem and changes](BIT-COMPLEXITY.md) for the two rational algorithms with bounded words. [EndOne.signedTime and EndFinite.finiteTime](../../Machine/BitResults.lean) prove the true-map residual, the call bounds and a polynomial binary tape tariff for the width-checked source programs. The signed rank identity coefficient and the finite-branch reward are rounded once per update. The continuous weights, quantiles and boxes stay exact. The [scope statement](BIT-COMPLEXITY.md#scope) separates the formal tape accounting from the mathematical machine implementation and external subroutine assumptions.

The preceding source snapshot is in `source-c56ae35.tar.gz`. Its original controllers remain available below. [Build and audit](validation/audit.log) and [archive digests](validation/archives.sha256) identify the checked files.

## Rational review algorithms at c56ae35

Use [Review.solution_source](../../FixedPoint/OpSource.lean) for the evaluated algorithm and its ordinary LP account. It constructs an answer from the input and fixed services. It needs no run or cost certificate from the caller. [Review.source_spec](../../FixedPoint/OpSource.lean) works with a basic LP solver and a distribution service. [Review.run](../../FixedPoint/Review.lean) specifies the mathematical controller, and the evaluator reads back exactly its point. [Review.viaLP_spec](../../FixedPoint/RationalSolution.lean) permits any ordinary exact LP backend that returns rational optima on rational inputs.
The input is a nonexpansive self-map of a nonempty finite cube, rational $1\le p<\infty$ and rational $0<\varepsilon\le1$. The controller dispatches on $p=1$ and proves $\|F(x)-x\|_p\le\varepsilon$ for the original map. The [source audit](IMPLEMENTATION.md#source-audit) states the exact service assumptions and cost model. The [proof map](IMPLEMENTATION.md#rational-review) compares the [signed](algorithm-review-rational-20261226/ell1-rational.pdf) and [finite-p](algorithm-review-rational-20261226/ellp-rational.pdf) notes with the manuscripts.

| Entry | What Lean checks |
| --- | --- |
| [Review.source_spec and Review.solution_source](../../FixedPoint/OpSource.lean) | Rational stored output, equality to the mathematical solver, original residual, [metered bounds](IMPLEMENTATION.md#operation-certificates) and LP sizes. The fixed solver also carries the ordinary LP ledger. |
| [Tariff.Steps.execute_spec](../../FixedPoint/OpExecute.lean) and [Tariff.Run.execute_spec](../../FixedPoint/OpDelivery.lean) | Execute the scalar and table constructors on typed references, check values and charge the selected branches and service reservations. |
| [Tariff.Finite.origins and relay_iff](../../FixedPoint/OpRelay.lean) | Every supplied row or terminal result has a rational response center. Returning the corresponding records is equivalent to the rational service law. |
| [Review.corner_value and retained](../../FixedPoint/OpConventions.lean) | Zero-slope corner ties preserve the conditional value. Unbisected cells, including repeated addresses, satisfy the two partition bounds. |
| [Review.operational and Review.solution_arithmetic](../../FixedPoint/OpHeadline.lean) | The earlier certificate statements now package the existence of the typed source trees. |
| [Tariff.Signed.operational](../../FixedPoint/OpSigned.lean) | Signed branch from the tolerance. [Signed.invoice_spec](../../FixedPoint/OpAdapter.lean) relates the ordinary LP adapter to the basic solver, including matrix preparation. |
| [Tariff.Finite.operational](../../FixedPoint/OpDriver.lean) | Finite branch from $p,\varepsilon$. $H^{97}\le (dp\Lambda/\tau)^{18\cdot401\cdot97/\tau}$. |
| [Tariff.Signed.distinct_sites](../../FixedPoint/OpColumns.lean) and [Tariff.Signed.solve_heights](../../FixedPoint/OpHeights.lean) | The indexed LP preserves every positive mass when repeated sites are merged. Unnormalized signed heights fit in $t+1$ bits after $t$ failed rounds. |
| [Tariff.signed_size, finite_size and unbounded_exact](../../FixedPoint/OpBits.lean) | Bit bounds for dyadic device values. Exact rational replies can require unbounded denominators even at fixed dimension and accuracy. |
| [One.Paper.headline](../../FixedPoint/PaperResult.lean) | Signed shifts, tangent LP at the preceding cloud, clipping and rank inversion, exact boxes, interval doubling, rational output and call bounds. |
| [RatGame.Design.headline](../../FixedPoint/RationalRate.lean) | Two games on the local simplex, rational power substitute, Bang flips and continuous multiplicative weights. Residual, query and LP counts and LP dimension bounds hold for every engine satisfying the game contract. |
| [RatGame.certified](../../FixedPoint/RationalClosure.lean) | Rationality propagates through the outer loop when the input, map replies and EAH interface preserve rational data. |
| [Review.rational and Review.rational_grid](../../FixedPoint/Review.lean) | Both branches, including a rounded-reply mode for an arbitrary real-valued map. The rational input hypotheses are discharged separately from nonexpansiveness. |
| [Review.solution_spec and Review.solution_grid](../../FixedPoint/RationalSolution.lean) | Rational output, original residual and resource bounds with rational exponent and accuracy. Exact mode assumes rational replies on rational queries. The grid theorem works for any nonexpansive map. Neither theorem needs a solver or game hypothesis from the caller. |
| [Review.solution_costs](../../FixedPoint/RationalAccounting.lean) | Also gives the list of per-step LP sizes and ordinary support-reduction calls for the signed controller. |
| [RatGame.bridge_rational](../../FixedPoint/RationalBackend.lean) | Real ellipsoid with a rational response interface. Its internal query displacement is paid for from the EAH tolerance, without moving any box boundary. |
| [Review.fromLP_spec](../../FixedPoint/Review.lean) | An exact-real reference instance using the verified ellipsoid and an ordinary LP backend. Its EAH centers need not be rational. |

Choose `Review.Mode.exact` when the map preserves rational points, `.grid false` to round just the reply or `.grid true` to also round the copy submitted to the oracle. Both grid modes retain logical points, interval endpoints and weights exactly. The EAH adapter in `Review.evaluated` uses real central cuts and transmits rational centers to the two game routines. It never rounds a distribution. Rational values are embedded in ℝ. The fixed LP selector uses classical choice.

The source recursion counts scalar arithmetic, tests and table construction outside primitive internals. It treats finite traversal, structural indices and reference routing as discrete control. The [audit](IMPLEMENTATION.md#source-audit) spells out which decisions are charged, why the signed LP tie and coarse-cell padding conventions may change the path, and which claims would require a compiler or a bit model. Older schedules below belong to different controllers.

With the pinned dependencies in place, run these commands from this directory.

```sh
sh check.sh
sh examples.sh
shasum -a 256 -c validation/sources.sha256
```

The [audit](validation/audit.log) covers the strict library build, [public declarations](MainResults.lean), [transitive axioms](Verify.lean), local Lean inventory, both review PDFs and their TeX sources, the three manuscript files and the toolchain pins. [Archive digests](validation/archives.sha256) identify the saved checkpoints. This directory is ignored by git.

---

## Historical operational snapshot

The sections below describe the earlier entry points and their own validation figures. Use the table above for the rational review algorithms.

## Local extension for c56ae35

**Start with [RealRun.kernel_bound](../../Legacy/KernelReplay.lean), [RealRun.headline](../../Legacy/Operational.lean) and [the manuscript map](IMPLEMENTATION.md#manuscript-map).** For a finite nonempty cube, a real $1\le p<\infty$, $0<\varepsilon\le1$ and an $\ell_p$ nonexpansive self-map $F$, give `FixedPoint.RealRun.solve` a fixed exact LP backend and the instance. Lean proves the output belongs to the cube and satisfies $\|F(x)-x\|_p\le\varepsilon$. It bounds the calls to $F$, LP solves including support reduction, every LP format and the scalar slots on the resulting trace. The [explicit bounds](IMPLEMENTATION.md#counts-and-theorem-statements) are polynomial in $d,\ln(1/\varepsilon)$ at $p=1$ and at most $(dp\Lambda/\tau)^{O(1/\tau)}$ at $p>1$ with the draft's $\Lambda$ and $\tau$.

The real-arithmetic schedule charges shared tables once and pads some loops to an upper bound. `Replay.safe` proves bounds for substituting the listed measured kernels into those slots. A global proof that every register read in the reference functions comes from a materialized array is still open. The Lean definitions are noncomputable over exact reals. These results do not certify the runtime of Lean reduction or of a binary implementation.

The signed walk now uses the previous-cloud tangent and exponential weights. It rounds the reward intervals inward and adjusts the step schedule for a positive margin. The finite-p controller uses the recovered polynomial game with enlarged windows. [Draft.window_obstruction](../../FixedPoint/Correspondence.lean) proves that its readouts cannot be identified with those in `overview.tex` by a change of basis. New quantile and simplex proofs apply separately to the draft. See [the remaining obligations](IMPLEMENTATION.md#what-remains-open).

| Question | Entry point |
|---|---|
| Where is the branch-by-branch cost? | [Bill](../../FixedPoint/Invoices.lean), [Ledger.replay_check](../../Legacy/GameTrace.lean), [RealRun.checked](../../Legacy/Operational.lean) |
| Which features of the current draft have separate proofs? | [DraftFeature](../../FixedPoint/DraftFeature.lean), [DraftLocal](../../FixedPoint/DraftLocal.lean), [DraftArithmetic](../../FixedPoint/DraftArithmetic.lean), [DraftPartition](../../FixedPoint/DraftPartition.lean), [Correspondence](../../FixedPoint/Correspondence.lean) |
| What is the LP contract? | [Arrays.Backend](../../FixedPoint/Arrays.lean) implements [EAH.Oracle](../../FixedPoint/BoxMachine.lean) and [Simplex.Solver](../../FixedPoint/Simplex.lean) |
| What runs at $p=1$? | [One.Machine.solve](../../FixedPoint/SignedOuter.lean), [endpoint_charges](../../FixedPoint/SignedResources.lean) |
| What runs at $p>1$? | [finiteRun](../../FixedPoint/Plan.lean), [finite_charges](../../FixedPoint/FiniteCharges.lean) |
| Can the partition be built from interval arrays? | [Front.run_eq](../../Legacy/Front.lean), [Tables.pass_cost](../../Legacy/Tables.lean) |
| What does each reported resource mean? | [Instance.cost](../../FixedPoint/Algorithm.lean), [Coverage](../../FixedPoint/Coverage.lean), [PassArithmetic](../../FixedPoint/PassArithmetic.lean) |
| How can the checks be repeated? | Run `sh check.sh` and `sh examples.sh` from this directory. See [audit](validation/audit.log), [build](validation/build.log), [public statements](validation/main-results.log), [axioms](validation/axioms.log) and [file hashes](validation/sources.sha256). |

The [symbolic examples](examples.sh) use $F(x)=1-x$ on the unit interval with $\varepsilon=1/2$ and $p=1,3/2$. See [example results](validation/examples.log). The local source archives preserve the initial v2 files, the first verified extension and the operational version. Their hashes are in [archives.sha256](validation/archives.sha256). They omit the toolchain and dependency cache. For manuscript hash checks run the scripts in the original directory layout with the three TeX inputs in its parent.

The Mac installation is local to `.lake`. The script selects it when present. To use Lake directly from this directory run the following commands.

```sh
export PATH="$PWD/.lake/toolchain/bin:$PATH"
export MATHLIB_CACHE_DIR="$PWD/.lake/mathlib-cache"
lake --wfail build
lake env lean MainResults.lean
lake env lean Verify.lean
```

## Historical v2 notes

The text below is preserved from the recovered archive. Its scope, old hashes, file counts and logs describe that baseline. The complete local copy from before these changes is [baseline-c56ae35.tar.gz](baseline-c56ae35.tar.gz). This checkout ignores `lean/*`. Preserve or copy this directory separately to keep the extension.

The project covers finite nonempty cubes and all real $1\le p<\infty$. The input is a cube self-map $F$ which is nonexpansive in $\ell_p$, together with $0<\varepsilon\le 1$. The guarantee concerns the **original** map,

$$
x\in[0,1]^d,\qquad \|F(x)-x\|_p\le\varepsilon .
$$

Start with [MainResults.lean](MainResults.lean) or its [printed output](main-results.txt). All names below are relative to `FixedPoint`. Importing `FixedPoint` loads the entire development.

| What to inspect | Theorem | Proof file |
|---|---|---|
| Common residual guarantee for $p\ge 1$ | `approximate` | [Result.lean](../../Legacy/Result.lean) |
| Existence of an EAH run for $p>1$, with both call budgets | `scheduled` | [Schedule.lean](../../FixedPoint/Schedule.lean) |
| Existence with the original path type | `solve` | [Solve.lean](../../FixedPoint/Solve.lean) |
| Soundness of every legal completed path and exclusion of a full failure sequence | `path_soundness` and `no_full_failure` | [Start.lean](../../FixedPoint/Start.lean) |
| The signed-shift algorithm for $p=1$ with a query counter and any admissible evaluator | `One.Evaluator.counted_solve` and `One.Evaluator.counted_sound` | [Work.lean](../../FixedPoint/Work.lean) |
| Residual and round bound for every completed signed-shift execution | `One.Input.soundness` | [OneVerified.lean](../../FixedPoint/OneVerified.lean) |

## Scope

These are mathematical existence and soundness proofs for the specified algorithms. A legal execution records the permitted choices of distributions, responses, updates and output. Lean proves the local choices exist, the quantitative estimates, and the impossibility of continuing to fail beyond the stated budget. The proofs use real arithmetic, classical choice and noncomputable definitions. The disjunctions in the existence proofs give mathematical alternatives. The formal execution types do not prescribe a particular tie-breaking implementation or trace every machine operation. Finite coordinate types are represented by `J` with `Fintype` and `Nonempty` instances. Path types also use decidable equality.

**The remaining implementation question is machine cost.** The project bounds mathematical dimensions, call capacities, support sizes, stored breakpoints, and dyadic query precisions. It does not extract a deterministic executable or verify its instruction count. For $p>1$ a cut or LP witness is a mathematical object. For $p=1$ the proofs do not bound all intermediate rational encoding lengths or the bit complexity of elimination, LP solution and inverse-rank evaluation. The two full running-time theorems in the manuscripts therefore remain stronger than the Lean results.

## The three interfaces for $p>1$

`main` in [Layout.lean](../../FixedPoint/Layout.lean) remains available as the modular reduction. All three additional arguments in its statement are now proved.

| Earlier argument | Instantiation | Principal proof |
|---|---|---|
| `EAH.Geometry` | `EAH.geometry` | [Ellipsoid.lean](../../FixedPoint/Ellipsoid.lean) and [Geometry.lean](../../FixedPoint/Geometry.lean) |
| `EAH.ExactLP` | `EAH.exact_lp` | [BoxDuality.lean](../../FixedPoint/BoxDuality.lean) and [Sparsify.lean](../../FixedPoint/Sparsify.lean) |
| A layout at every state | `exact_layout` | [ExactLayout.lean](../../FixedPoint/ExactLayout.lean) |

**Central cuts.** The proof represents an ellipsoid as an affine image of a Euclidean ball. It checks half-ball containment and determinant shrinkage, including dimension one. Mathlib's change-of-variables formula relates the determinant to volume. [Engine.lean](../../FixedPoint/Engine.lean) handles coordinate cuts, payoff cuts, early termination and recovery. Both games use the same procedure.

**The box LP.** For a maximum of the lower envelope of finitely many affine payoffs on a box, the convex hull of the active gradients meets the outward normal cone. Separation would otherwise give a feasible direction improving all active rows. This gives a primal and dual optimum of equal value, including for degenerate boxes. The proof uses Mathlib's convexity, finite convex hull and separation results. Eliminating affine dependencies produces linearly independent positive row columns $(1,g_a)$, hence at most $n+1$ positive response weights. The LP result is specialized to the box game. It makes no claim of a general-purpose executable LP solver.

**Exact step weights.** [Median.lean](../../FixedPoint/Median.lean) splits mass proportionally and [Integral.lean](../../FixedPoint/Integral.lean) proves that the cumulative distribution is unchanged at every real argument. Midpoint sums agree with interval masses at aligned endpoints, including zero-length padding. [Splits.lean](../../FixedPoint/Splits.lean) constructs the bisection trees and bounds the leaves using separation at each depth. The two tests use the same spacing threshold $K$ and mass thresholds $1/K$ and $1/N$. The stronger mass test can run from the root. Interior children of a well-spaced interval inherit its spacing.

The proof first considers a common refinement for all possible tests. It then transfers the selected trees to a refinement retaining just their window boundaries and medians. `Frame.run_stored` in [CoarseGame.lean](../../FixedPoint/CoarseGame.lean) ties every retained trial to its chosen fine cell. `Prefix.stored` in [Storage.lean](../../FixedPoint/Storage.lean) proves the density can be represented on each axis with at most $t(1+2n_e+2(n_{\rm out}+1))$ breakpoints after $t$ updates. The large mesh is used for the proof. A program implementing these operations can work with the changes of density.

## The two games and the estimates

[Problem.lean](../../FixedPoint/Problem.lean) and [Minty.lean](../../FixedPoint/Minty.lean) give discounting and the residual inequality. [Taylor.lean](../../FixedPoint/Taylor.lean), [Approximation.lean](../../FixedPoint/Approximation.lean) and [Features.lean](../../FixedPoint/Features.lean) justify a common truncated binomial polynomial. The derivative of the normalized truncation leaves one residual monomial, which yields the error estimate by the mean value theorem. This proof covers every real $p>1$ uniformly.

[FineGame.lean](../../FixedPoint/FineGame.lean) and [Round.lean](../../FixedPoint/Round.lean) derive the signed boundary coefficient `Trial.c` from the returned law. [HopeBox.lean](../../FixedPoint/HopeBox.lean), [Bang.lean](../../FixedPoint/Bang.lean) and [Responses.lean](../../FixedPoint/Responses.lean) encode the $2d$ median hypotheses and choose one box before receiving its coefficients. [Selection.lean](../../FixedPoint/Selection.lean), [Rewards.lean](../../FixedPoint/Rewards.lean) and [Weights.lean](../../FixedPoint/Weights.lean) establish hypothesis selection, the reward bounds and multiplicative progress.

The choices $B,S,H,L,M,K,N$ follow `overview.tex`. The scale factor $M$ is called `Problem.factor` to distinguish it from the Minty gap. The proof pads coarse labels to $n_c=\lfloor 5HBK\rfloor$ and endpoints to $n_e=\lfloor8HBN\rfloor$. The initial neighborhood uses $\rho=\gamma\varepsilon/(1024d)$ and $\gamma=\varepsilon/(8d)$. The round budget is

$$
T_{\rm MW}=\left\lfloor\frac{d\ln(1/\rho)}{\ln(3/2)-3/8}\right\rfloor+1.
$$

`Problem.costs` in [CallBounds.lean](../../FixedPoint/CallBounds.lean) counts any nested schedule within the EAH limits. Its bounds are $T_{\rm MW}N_cN_f$ queries and $T_{\rm MW}(1+N_c)$ LPs, with $N_c,N_f$ the two cut budgets. The counted rows include padding. [DegreeBounds.lean](../../FixedPoint/DegreeBounds.lean) and [Growth.lean](../../FixedPoint/Growth.lean) yield an explicit, deliberately loose query envelope $X^{740\max(1,1/(p-1))}$, where $X=65536+1/(\ln(3/2)-3/8)+d+p+\ln(1/\varepsilon)+1/(p-1)$. These powers are upper bounds from composing elementary estimates.

## The endpoint $p=1$

This part follows the signed-coordinate-shift draft `ell1_fixed_points.tex`.

1. [SignedShift.lean](../../FixedPoint/SignedShift.lean) proves feasibility of the LP on $\{\pm e_i\}$ under evaluator error. [Moments.lean](../../FixedPoint/Moments.lean) upper bounds the sum of log moments by a linear tangent. The elimination routine shared with the box LP preserves balance and can only decrease this bound. The manuscript compares both endpoints directly. Either rule suffices for the walk invariant.
2. [Walk.lean](../../FixedPoint/Walk.lean), [Trim.lean](../../FixedPoint/Trim.lean) and [Balance.lean](../../FixedPoint/Balance.lean) prove stopping, proportional renormalization after trimming, the clipping sign test, support at most $d+1$, and total coordinate span at most $1/8$.
3. [Ranks.lean](../../FixedPoint/Ranks.lean) and [Transfer.lean](../../FixedPoint/Transfer.lean) construct $X$ by inverting the continuous rank function. The transformed map $G(u)=u+(f(X(u))-X(u))/2$ has gap $\gamma/(2M)$ for $M$ cells. [OneRound.lean](../../FixedPoint/OneRound.lean) proves that a failed round doubles at least one comparator cell while charging at most $1/4$ of the total normalized mass. [OneWeights.lean](../../FixedPoint/OneWeights.lean) proves that each axis needs at most $2t$ change points and exponents between $0$ and $t$.
4. [Dyadic.lean](../../FixedPoint/Dyadic.lean) converts a coordinatewise $2^{-b}$ evaluation guarantee on dyadic inputs into the two error guarantees used by the algorithm. The result `One.Evaluator.solve` records use of that evaluator for every inner walk and every outer residual test. `One.Input.solve` is the simpler statement with only problem data.
5. [Work.lean](../../FixedPoint/Work.lean) adds an explicit call counter to the walk. It charges every candidate in the signed pool once. Both LP feasibility and pruning use those evaluated residuals. The final test charges every surviving atom, even on a round where an implementation could stop early. `One.Evaluator.counted_sound` bounds this counter for every counted execution.

The endpoint proof uses the real choices $\gamma=\varepsilon/(8d)$ and $\tau=\varepsilon/2$ in the allowed ranges, and a dyadic mesh size. Queries to the supplied evaluator and the returned point are dyadic. With $T=\lfloor d\ln(M)/(\ln(2)/2)\rfloor+1$ and the walk limit $N$, the reserved evaluation budget is $T(2d(d+1)N+d+1)$. `One.Walk.pool_size` bounds the candidates in each pool. `One.Input.query_size` bounds this budget by $(65536+d+\ln(1/\varepsilon))^{69}$. `One.Input.precisions` bounds the requested precision for both kinds of calls.

## Reproducing the checks

Lean is pinned to **4.24.0**. The manifest pins Mathlib at `f897ebcf72cd16f89ab4577d0c826cd14afaafc7`. From the extracted `LpFixedPoints` directory, with `elan` available, run

```sh
lake exe cache get
lake --wfail build
lake env lean MainResults.lean
lake env lean Verify.lean
```

[Verify.lean](Verify.lean) requests the axiom dependencies of all 524 named theorems in the 64 proof modules. See [build.txt](build.txt) and [axioms.txt](axioms.txt). The recorded checks use cached copies of the pinned dependencies. The axiom output combines two batches of the same checks in source order. The archive contains sources, configuration and logs. The declared assumptions of a theorem are visible in its type. The separate axiom audit checks dependencies on foundational axioms. All reported axiom dependencies are contained in `propext`, `Classical.choice` and `Quot.sound`.

The reference drafts are identified by their SHA-256 digests.

| Source | SHA-256 |
|---|---|
| `overview.tex` | `a9d2afed93602a5b0467118db1a2968605a49da5ae2411db39b70b062bf073ad` |
| `ell1_fixed_points.tex` | `8c19b851b9afbdfc041ac6b90dc816d089af650cc1125f3cf01fe961657e9fe3` |
