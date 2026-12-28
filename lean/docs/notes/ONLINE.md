# Online generation for both rational algorithms

**Two fixed, executable controllers now generate requests from the input and past replies.** Lean checks the online scheduling and the generated arithmetic against the binary interpreter and proves the original residual for every answer released by the driver. It does not yet prove that every legal play releases an answer. The difference matters even with exact rational arithmetic.

The latest results are [signedOnline and finiteOnline](../../Machine/OnlineResults.lean). The previous [binary replay](MACHINE.md) and [bit-cost proof](BIT-PROOF.md) remain in force for the mathematical plays. Those plays are not used to initialize the new machine. The [local simulation interface](../../Machine/OnlineProgress.lean) isolates the missing proof.

## What the public theorems say

All unqualified names below are in `FixedPoint.Online`. The full compiler output is in [main-results.log](validation/main-results.log). Here `x : Input` has dimension `x.d > 0`, rational `x.p` and `x.eps` and a Boolean `x.snap` for the transmitted copy. The mathematical inputs supply the cube self-map, nonexpansion and the accuracy range. The coordinate type is `Fin x.d`.

| Theorem | Additional hypotheses | Conclusion on an answer `y` |
| --- | --- | --- |
| `signedOnline P hp he h k b` | `P : One.Input (Fin x.d)`, `x.p = 1`, `↑x.eps = P.ε`, `Honest x.d P.F o` | `y.length = x.d`, `InCube v` and `One.dist₁ (P.F v) v ≤ P.ε` |
| `finiteOnline P hp he h k b` | `P : Problem (Fin x.d)`, `↑x.p = P.p`, `↑x.eps = P.ε`, `Honest x.d P.F₀ o` | `y.length = x.d`, `InCube v` and `dp P.p (P.F₀ v) v ≤ P.ε` |

Here `v = Check.vector x.d y`. Both theorems also prove `Costs N N x z.1` and `z.2 ≠ .fuel`, where `z = run x k o b` and `N = ceiling x k`. The cutoff exponent `k` is fixed independently of a run. The proofs hold for every `k`, including values too small to solve the problem. They allow `.stopped`, covering a failed guard, insufficient capacity, malformed service traffic or a failed final consistency check. In fact the tests exercise this exit. The theorem therefore gives **partial correctness, bounded online execution and a precise proof obligation for total correctness**.

The external primitive has type `Service S = S → Request → List ℚ × S`. Its state starts at `b : S`. Each call has just one packet and one old backend state. `Honest` constrains the map replies on well-formed cube queries by the same nearest-dyadic convention as the bit checkpoint. It quantifies over backend states. It grants no LP optimality, EAH guarantee or complexity bound. Those properties are needed to prove progress and service time. An arbitrary function of this type could take arbitrarily long or supply a bad law. It receives no register file, syntax tree or output witness.

## Execution and accounting

[OnlineCore](../../Machine/OnlineCore.lean) defines a closed language of exact rational expressions, writes, tests, bounded counter loops, requests and exits. `solver` in [OnlinePrograms](../../Machine/OnlinePrograms.lean) branches on `p = 1`. Its two subtrees are fixed values of type `C`. Syntax helpers build constant subtrees before execution. No expression or instruction has a function field. The program cannot inspect future replies.

* The initial registers are the cutoff, dimension, exponent, accuracy and snap bit. Memory is a newest-first list of entries. A key is a name and three natural indices. Scalars, vectors, matrices and three-index tables have separate name spaces. Indices are natural floors of the evaluated expressions. A missing entry reads zero. Loop bounds are evaluated on entry. The test sees the current counter and current memory before every iteration.
* A call gathers the requested initial segment of `wire`, clears the old response and suspends the remaining frames. `replyTo` checks the next reply's length and word sizes, restores the continuation and retains the exchange for a final consistency check. All map, LP, inner-game and outer-game branches depend on values read during the play. `interact` runs to the next external event. `compiled` performs the same turn by generating the arithmetic instructions online. [OnlineDrive](../../Machine/OnlineDrive.lean) repeatedly uses `interact`.
* [OnlineRead](../../Machine/OnlineRead.lean) locates keys by sequential search and packs the heap values, zero, current reply and a second zero on a binary tape. `locate_get`, `answer_get` and `binary_read` prove the addresses and default cases. `emit` generates a load at the resolved offset or a finite stack expression. The indices are calculated in the source language. Their nested reads are charged. [OnlineEmit.simulate](../../Machine/OnlineEmit.lean) proves the exact stack effect of `TM.run` for any continuation stack and bus. The emitted code never consumes an external packet.
* [OnlineStable](../../Machine/OnlineStable.lean) proves preservation of the memory and counter bounds. [OnlineDispatch.generates](../../Machine/OnlineDispatch.lean) identifies the next binary-expression dispatch with the direct step, including branches, stores, requests, the saved state and all failure cases. [OnlineCycle.cycle_ok](../../Machine/OnlineCycle.lean) extends this to an entire turn. [OnlineSession.uniform](../../Machine/OnlineSession.lean), `play_session` and `controller` do this after any number of replies. This compares two executions of the **new fixed program** using the existing `TM.run` backend. No theorem identifies its terminal state with the old `TM.EndOne.signedImage` or `TM.EndFinite.finiteImage` for a chosen mathematical play.

### Proved counters

Write $s=$ `inputSize x`, the dimension plus the four base-two floor logarithms of numerator magnitudes and denominators of the two reduced rationals, plus 11. Use $N=s^{k+1}$ for both program guards. The dimension contributes linearly, as required for input and output coordinates. In this paragraph $N$ is a resource cutoff, distinct from the number of fine intervals. Put
$$
 A=(\operatorname{poly}(\text{solver}))(N),\qquad
 M=5+A+N+2,\qquad w=(3N+6)A .
$$
`total_eq` gives the polynomial in $s$ by composition for each fixed $k$. The argument of `run` never includes that polynomial or a bound supplied for a particular trajectory. Its executable budget is `price N solver`.

[OnlineFuel](../../Machine/OnlineFuel.lean) budgets both branches and reserves the cost of the test, counter and body $N$ times at each loop. [OnlineFlow](../../Machine/OnlineFlow.lean) proves that remaining work decreases, including across suspensions. [OnlineCharge](../../Machine/OnlineCharge.lean) counts the generated instructions by `TM.work`, bounds every nested key search and allows a full sweep for each possible output record. For a prefix, including the next event, `Costs` gives

| Measured quantity | Upper bound |
| --- | --- |
| Dispatches with a live frame | $A$ |
| Generated arithmetic instructions, including loads | $A$ |
| Indexed record probes, including the wire reservation | $AM$ |
| Completed exchanges in history | $A$ |
| Rationals in each saved request or reply | $N$ |
| Current serialized value tape | $M(2w+3)$ bits |

The generated work is accumulated in `Meter` and `Session`. The executable driver can omit these counters by the turn equality. It may attempt one last refused exchange, so $A+1$ bounds even attempts. `bitsOK` checks reduced component floor logarithms. It never rounds a value. `Within` uses the larger scalar width $3N+5$, covering the initialized registers, counters and returned records. `val_bound` gives width at most $(3N+6)\operatorname{nodes}(e)$ for an expression, and `digitBound` bounds its integer addresses. Each active expression has at most $A$ charged nodes. This analysis concerns generation, dispatch and address lookup. It does not count every bit transition of the Lean runtime, the diagnostic check below or internal service work.

## How the source is represented

This is the [rational signed note](algorithm-review-rational-20261226/ell1-rational.pdf) and [rational finite note](algorithm-review-rational-20261226/ellp-rational.pdf) with the two [bit-cost changes](BIT-COMPLEXITY.md). The following correspondence is a manual source audit. The mathematical lemmas in the last column concern the earlier typed play. Their hypotheses still need to be established from the actual registers, instruction by instruction.

| Draft and rational note | Online code | Prior mathematical proof |
| --- | --- | --- |
| `main.tex` 194–368 and signed pp. 1–3 | [Signed.setup, denom, tangent, expand, optimize](../../Machine/OnlineSigned.lean) | `PaperSchedule`, `PaperLP`, `PaperLattice`, `BitTick` and `BitBasic` |
| `main.tex` 369–464 and signed pp. 2, 4 | [invert, insertKnot, areaTo](../../Machine/OnlineDensity.lean) and `Signed.physical` | `PaperRank`, `BitRank` and `BitRankScale` |
| `main.tex` 465 onward and signed pp. 2, 4 | `Signed.screen`, `doubleIntervals` | `PaperCover`, `BitSigned` and `BitOuter` |
| `overview.tex` 125–190 and finite pp. 1–2 | [Finite.constants, series, power](../../Machine/OnlineScale.lean) and `Finite.accept` | `RationalScale`, `RationalParameters`, `RationalPower`, `RationalTest` and `RationalOracle` |
| `overview.tex` 202–317, 765–808 and finite p. 3 | [preparePieces, vertex, interpolate, bracket, innerGame](../../Machine/OnlineFeatures.lean) | `Pieces`, `SimplexField`, `RationalInterpolation`, `RationalInner` and `BitFine` |
| `overview.tex` 482–531, 809 onward and finite pp. 4–5 | `partitions`, `coarseCells`, `labels` and `coarseFeatures` | `RationalMesh`, `RationalBox` and `OpConventions` |
| `overview.tex` 532–609 and finite p. 5 | [openOuter, table, bang, choose, gradient, select, game](../../Machine/OnlineGames.lean) | `RationalBang`, `RationalResponse` and `BitCoarse` |
| `overview.tex` 70–124, 610–696 and finite pp. 4, 6 | [condition, reward, update](../../Machine/OnlineUpdate.lean) | `RationalChoice`, `RationalRewards`, `BitReward`, `BitRefresh` and `BitController` |

### Signed

Coordinates in the cloud are integer lattice indices. `remain` is $(1-h/(2d))^j$ after step $j$. The pool enumerates coordinate, negative then positive direction, then the prior atom. The two signed moments for each coordinate use the previous cloud only. The price column is the sum of candidate moments divided by those stored denominators. Omitting the constant $-2d$ preserves the optimum.

The controller keeps repeated columns and may query a duplicate again. Identical lattice points have equal price and balance data under the deterministic map. Adding their masses projects to the distinct-point LP and any distinct law lifts by assigning each mass to one copy. A vertex cannot use two identical columns positively, since an equal transfer in either direction gives a feasible segment. Thus filtering individual positive masses by $\zeta$ has the intended support semantics. This argument requires a **basic** answer. The chosen optimum may depend on column order. Proportional renormalization after filtering is unnecessary because only the surviving support is used. `screen` remembers the first passing point while querying all surviving atoms.

The density is continuous in the sense of a measure on the interval, represented by finitely many positive step heights. The rank uses $s_j=\lceil2Z_j\rceil/2$ and $\psi_j(v)=(s_jv+A_j(v))/(s_j+Z_j)$, where $A_j$ is unnormalized area. `invert` subtracts the areas of full pieces, then divides the remaining area by the local height plus the bias. The proxy is $\operatorname{clip}(z)+(Y-x)/2$. A failure splits at the true two extrema and doubles exactly the intervening heights. There is no grid enlargement. The auxiliary rank argument and potential are in the [bit appendix](BIT-PROOF.md#signed-rank).

### Finite $p>1$

The power expression uses the degree $M+6$ binomial recurrence and the linear continuation after $M$ doublings. Integer exponents bypass the fractional branch. Fine quantiles, coarse quantiles, medians and geometric marks are exact. Invalid and repeated coarse addresses may alias valid spans. The final mark at 1 is represented by the implicit right boundary. Each valid span ends at the next strictly larger mark or at 1. For $v>0$ the selected left endpoint is the greatest mark strictly below $v$. At zero it is zero. This assigns a shared endpoint to the left cell. The optional longest-cell padding on p. 4 of the note is omitted, as in [the retained-span proof](../../FixedPoint/OpConventions.lean). All addresses for the marked family are present, including duplicates.

Each geometric piece has a fixed simplex block. The nonzero coordinates at a node are $(1-\theta)\theta^i$ followed by $\theta^n$. `preparePieces` orders the half-cell radii geometrically and mirrors them. The first containing block resolves ties consistently in both games. `coarseFeatures` finds the interpolation site by division and floor with a final-interval clamp. On a shared node either representation gives the same vertex, since one coefficient is zero. `bracket` uses the same extended final node as `respondI`. It keeps a positive and a nonpositive endpoint and halves the index distance. Only the index bit depth is visited. It never allocates all the interpolation sites.

The outer box stores both endpoints of each coordinate block. `weights` uses $3T+\sum\chi\xi$ with $\xi$ normalized in the sup norm. A zero row is skipped. `bang` scans interior edges in coordinate order, flips the first eligible sign with projection magnitude at most $2/3$ and recomputes the weights. `choose` uses the first nonpositive pooled endpoint or the final endpoint. The nested game gets a new service state while the outer game is suspended. On inner failure the two face coefficients are stored with signs $(-c^{I,-},c^{I,+})$. `gradient` adds both contributions even if their feature blocks agree. The row places this gradient in the minimizing hypothesis and uses constant $8\bar E^I$.

For each positive hypothesis mass `condition` sums the unnormalized slopes. A coordinate contributes $\max\{aL,aU\}$ to the optimum. Dividing the total including the intercept by the positive mass gives the conditional value. This also resolves zero-slope ties without forming a witness corner. The minimizing group is normalized exactly. Zero posterior rows do not contribute to the union indicator. The other two terms are the wrong half of the winning coordinate and the conditional residual divided by $\mu/2+8\mathbb E\bar E^I$. After splitting at the median, fine points and associated coarse endpoints, evaluate at the midpoint of each open piece. All indicators are constant there. Only the multiplier's input is rounded to $\widehat r=\lceil64d r\rceil/(64d)$, and the new height is the old height times $1+\widehat r/2$. The next integrals divide by the updated area. There is no discrete pool of experts. The potential comparison uses the profile almost everywhere and the mathematical convention for isolated endpoints.

## Wire formats and final check

All indices start at zero. A wire is a list of rationals. The two game levels have independent sessions. `coarseOpen` starts the outer game of a round and `fineOpen` starts the inner game for a particular outer center. If an inner point passes, the answer exits both games immediately.

| Port | Request in order | Required reply for progress |
| --- | --- | --- |
| `map` | $B$, then $d$ coordinates of the transmitted point | $d$ true coordinates rounded to $2^{-B}$, nearest with ties down |
| `basic` | Column count $m$, dimension $d$, the $md$ balances in column order, then $m$ prices | $m$ masses of an exact basic optimum including zeros, with the simplex row and nonnegativity implicit |
| `coarseOpen`, `fineOpen` | Dimension $a$, $\eta=\zeta/2$, $a$ lower and $a$ upper endpoints | $0$, then $a$ center coordinates inside the box |
| `coarseRow`, `fineRow` | Intercept, then $a$ gradient entries | Either a new center as above, or $1$ followed by one mass per submitted row in chronological order |

The map device is the rounded branch of the notes, including when the map happens to take rational values. The transmitted coordinates are either the original point or its rounded copy. Nothing rounds the logical point, quantiles, weights or hypothesis box endpoints. For $u=2^B x\ge0$ the transmitted index $\lceil u-1/2\rceil_+$ is $\lfloor u\rfloor$ through the half tie and increases by one above it.

For LP and EAH the progress argument needs real contracts, beyond `Honest`. Use the deterministic rational LP and EAH interfaces and size conditions in [BIT-PROOF](BIT-PROOF.md#binary-model-and-the-two-bounds). In particular every center has a polynomial length bound independent of prior row lengths. The final law has at most $a+2$ positive entries and expected affine payoff at most $2\eta$ everywhere on the box. Center count and returned word lengths must satisfy the service bounds. Neither the controller nor the final checker assumes that an arbitrary rational optimizer has short words. A sparse representation of the law can be expanded using the saved row numbers, with zeros elsewhere. This uses only the number of calls actually made. The online service never has to find the exact ceiling of an analytic ellipsoid bound. The service implementations and the proof that a concrete service meets these contracts are separate from this Lean result.

**One added diagnostic, no numerical change.** When the program reaches `.finish`, `audit` recomputes the *same* acceptance test on the logical candidate and a matching saved map exchange. It requires the correct dimension, a cube point, and a past query with exactly the stipulated precision and transmitted coordinates. Scanning the history is needed on the signed branch because later support queries may follow the first hit. It introduces no new calls. This is an explicit consistency check. Its redundancy on the intended legal paths is part of the missing simulation.

* [OnlineCheck](../../Machine/OnlineCheck.lean) verifies the rational logarithm ceiling, ties, binomial summands and partial sums, fractional recursion and piecewise power against `Grid.round` and `RatGame.pw`. [OnlineHeaders](../../Machine/OnlineHeaders.lean) identifies the actual precision and depth formulas. `Check.oneB_eq` uses the signed homotopy length and an exact integer logarithm ceiling. `Check.many_eq` identifies both $B$ and $M$.
* [OnlineReceipt](../../Machine/OnlineReceipt.lean) checks the exchange at the right transmitted point. [OnlineAccept](../../Machine/OnlineAccept.lean) converts the two rational comparisons to `One.Paper.accept` and `RatGame.Data.success`. `signedOnline` and `finiteOnline` then use an actual previous exchange from `play_session`. The correctness premise is a statement about the map on arbitrary inputs to its port. There is no assumed residual, output certificate or list of future replies.

## What would finish the theorem

[OnlineProgress](../../Machine/OnlineProgress.lean) gives a sufficient **local** theorem. For a fixed service and starting state define a relation on a cursor and the current backend state. A value of `Simulation K W x o seed` must prove all four clauses.

1. The initial cursor and backend state are related.
2. A related cursor is `Enabled`. The stack is nonempty. A pending write fits its bit guard. A pending assertion is true. A loop or call has a bounded length. At a finish instruction the length fits and the saved-response test succeeds.
3. Every internal dispatch preserves the relation with the same history and backend state.
4. At an actual request, the backend reply passes `replyTo` and the resulting cursor and backend state are related.

`turn` and `progress` derive the absence of `.stopped` by induction on execution. `reaches` combines this with `running` and yields an answer. Thus the remaining high-level lemma for **each** branch is to construct this relation, for an exponent $k$ independent of the instance and a backend satisfying the indicated LP and EAH contracts. For the second branch $k$ may depend on fixed rational $p>1$. The preliminary online conclusions do not invoke `Simulation`. No instance for the two full programs is claimed here.

The relation has to include the following mathematical information. Establishing only that the guard values have been written is insufficient.

* In `Signed.homotopy` relate the old, candidate and price tables to the previous cloud and the signed lattice. Maintain the time and moment formulas through each counter. After the basic reply use feasibility, concentration and the vertex width theorem. Use the true CDF and the auxiliary inverse rank simultaneously. At a failed round carry the potential of `BitSigned`. It must rule out the terminal `.guard 0`.
* For the finite controller relate each exact piece, endpoint label and block coordinate to the quantile and interpolation lemmas. Keep the current signs and energy bound, then the response under the inner box. Relate each chronological row index to the stored face, key, coefficient and hypothesis tables. Include the suspended outer state while the inner game is active. Identify the resulting conditional law with the ticket used by `RatGame.Bank.fixedAdvance`. The potential in `RatGame.Bank.impossible` must exclude a final exhausted round.
* In both branches record the map request and logical point that generated the successful test. Establish every counter and intermediate width guard from the stored formulas and the service size hypotheses. Different admissible tie orders can lead to different transcripts. The relation needs the local feasibility and potential inequalities for the chosen tables. Equality of exploratory paths with an arbitrary prior replay would be too strong.

This is a substantive controller-to-analysis proof obligation. Merely compiling the elementary binary operations would leave it open.

## Bit-model accounting beyond the proved counters

The following is a mathematical implementation argument and a guide to the missing proof. It is **outside** the `Costs` predicate.

For a fixed rational $p$, cap estimates can use the signed $H$ in the [bit appendix](BIT-PROOF.md) or the integer bound
$$
 \overline H=(d\lceil p\rceil\Lambda\lceil1/\tau\rceil)^{\lceil18\cdot401/\tau\rceil},
 \qquad \Lambda=\lceil\log_2(2d/\varepsilon)\rceil,\quad \tau=\min(1,p-1)
$$
for the finite branch. With $0<\varepsilon\le1$ the precision logarithm is bounded in terms of $s$. No exponent uniform as $p$ decreases to one is claimed. The following points are essential when choosing $k$.

* At signed epoch $t$, heights are $2^i$, $0\le i\le t$. If the old endpoints have common denominator $D$, the simultaneous new denominator divides $D h^{-1}\prod_{i=0}^t(2s_j+2^{i+1})$ on axis $j$. Only one copy of $D$ is needed because $2s_j$ is integral. The time, lattice powers and signed balance rows have polynomial widths independent of the previous LP objective. The basic law resets the mass width using the balance matrix alone. Repeated columns do not change this argument.
* For the finite branch, use the same common height denominator $H_t=(128d)^t$ on all pieces. The integer numerators $a_i$ are positive. The bound $r_j\le2+4/\mu$ from `BitReward` bounds their bit lengths by $O(1+t\log(2+d/\mu))$. Suppose the current endpoint denominator is $D$. If $U$ and $U_i$ are the total and prefix areas in units of $1/(D H_t)$, a quantile with target $a/b$ in piece $i$ lies at
  $$
    u_i + \frac{aU-bU_i}{bD a_i}.
  $$
  All targets have denominators dividing $2NR$ in the notation of the finite note. One copy of $D$, the product of the height numerators, $2NR$ and the geometric-mark denominators therefore suffice for all new knots. The logarithmic increment is polynomial. There are at most $3(N+1)+1$ new knots per epoch per axis and a polynomial number of epochs. Neither an exact median nor a box endpoint needs rounding.
* Primitive sums and products of polynomially many polynomial-width terms have polynomial width when a common denominator or product of denominators is used once. Use this argument by stages. The geometric powers, binomial terms and partial sums, normalized coordinates, and bisection all have polynomial bit lengths. Bisection carries indices. Sign flips carry signs. A fresh center has length bounded independently of the response rows. A law has length polynomial in its game data. There are only two nested levels. Division by a positive group probability uses its exact reduced numerator and denominator. At the outer update only the rounded multiplier enters the next height. These resets matter because repeatedly squaring an unrestricted register would invalidate a polynomial word bound. A proof for the earlier typed cells does not automatically cover this new memory layout.
* The cutoff $N=s^{k+1}$ in the machine can dominate any fixed polynomial in $s$ by increasing $k$, since $s\ge11$. One must establish bounds on **uncapped legal execution** before choosing that exponent. The counter theorem alone cannot justify the choice. In particular taking $k$ to depend on a completed transcript would not be a uniform bound.

Given such a simulation and fixed $k$, a binary lowering can use append-only indexed records, a stack of program labels and two feedback channels. Each key in these two programs has a name chosen from a fixed finite set and three bounded index fields. Missing records have an explicit zero value. One sweep costs polynomial time in $M,w$, and the syntax per frame has bounded size apart from the counters. A stack push introduces at most one extra live frame. Rebuilding the serialized value heap for every evaluation still requires only polynomial time. The elementary routines can use the binary field and scan results in [MACHINE](MACHINE.md), with schoolbook products, division and gcd as in [BitTape](../../Machine/BitTape.lean). The total length of stored wire lists is at most $2NA$ rationals plus tags. The convention for $N$ in this paragraph is the machine cutoff.

The final consistency check runs at most once. It can scan at most $A$ exchanges. For a matching packet the signed check needs at most $d$ terms and the same power and integer logarithm used for the precision. The finite check evaluates $d+1$ scores. A fractional power needs at most $M+1$ series evaluations, each using $M+6$ recurrence updates, where $M$ here is the power depth of the finite note. Each update appends factors of polynomial width to the current term. Even multiplying all term denominators once for a partial sum gives polynomial width. Simple list indexing adds at most a linear scan per coordinate. The special checker and arithmetic primitives still need a counted binary lowering. External service costs must be added from the backend contracts. The upper bound on dispatches by itself is not a Turing-time proof.

## Reproduce

Use Lean 4.24.0 and Mathlib `f897ebcf72cd16f89ab4577d0c826cd14afaafc7`. Run from `lean/` in the pinned checkout.

~~~sh
sh check.sh
sh examples.sh
shasum -a 256 -c validation/sources.sha256
shasum -a 256 -c validation/examples.sha256
shasum -a 256 -c validation/archives.sha256
~~~

The commands run the strict Lake build, both public entry points, the declaration and source audit, and executable examples. [The regression script](examples.sh) adds 41 checks. The reduced test schedules deliberately include synthetic and inadmissible responses to exercise the paths. Examples include the signed balance columns $1/4,-57/256$ and prices $41/20,41/20$, the three inner query choices $0,1/2,1/4$, repeated callbacks, a zero-mass row, a failed receipt and a second signed LP with duplicate zero columns. One guard checks 136 values of the finite power recurrence against the separate rational checker. Further tests trigger a Bang flip and select between two positive conditional groups. The only runs of the unmodified schedules in the executable tests use intentionally insufficient cutoffs. No practical runtime claim is inferred from them.

[The replay archive](tape-c56ae35.tar.gz) has SHA-256 `fbce1aef7a155c955b9723ad38a51c9152f565666c04ec5c84f3b850bb38ab6c`. The [audit](audit.py) checks the 295 earlier proof modules byte for byte and preserves every prior audit entry. The TeX and review PDF pins are unchanged.
