# Standalone rational LP and ellipsoid against hope

**The two entry points are [`FixedPoint.Binary.signedLP` and `FixedPoint.Binary.finiteLP`](../../Machine/RSResults.lean).** They use the unchanged four-tape machine. Both take an ordinary rational linear optimization function and a nearest-dyadic query for the given map. Neither takes an EAH engine, a transcript, a termination hypothesis, an arbitrary bound on the size of an LP optimizer, or a fixed-point witness.

Lean checks the LP reduction, the rational center evaluator, the game algorithm and its protocol, all wire bounds, the LP and row counts, the adapters, and the controller's binary transitions. The polynomial-time implementation of ordinary exact rational LP is a standard external theorem. The [bit implementation argument](#bit-implementation) below covers memoization, rational arithmetic and dispatch inside the service. Lean proves its numerical and counting bounds. It does not compile that private implementation to a further transition table. Timing arbitrary Lean functions satisfying a semantic interface would require additional hypotheses.

## Dependency map

| Target | Local imports | Public definitions and results |
|---|---|---|
| [`RationalLP`](../../RationalLP.lean) | Its own four modules | `PolyOracle.LP.Solver`, `recover`, `recover_calls`, `chosen_width`, `value_width`, `alternative` |
| [`RationalEAH`](../../RationalEAH.lean) | Its own nineteen modules and the public `RationalLP` | `PolyOracle.Provider.beginGame`, `query`, `exchange`, `exchange_ok`, `counted`, `rational_game` |
| [Signed LP adapter](../../Machine/RSLP.lean) | Public `RationalLP` and the existing signed packet specification | `FixedPoint.ServiceBridge.basic_ok` |
| [Session adapter](../../Machine/RSAdapter.lean) | Public `RationalEAH` via [RSFields](../../Machine/RSFields.lean), the LP adapter and the existing protocol | `deliver`, `open_ok`, `turn_ok`, `paused`, `backend` |
| [Four-tape composition](../../Machine/RSResults.lean) | The adapter and [MTServices](../../Machine/MTServices.lean) | `signedLP`, `finiteLP` |

Both libraries are independent Lake targets. The [actual import edges](validation/service-imports.log) are checked. LP contains no EAH dependency. Neither library imports a `FixedPoint` module. The distribution, elimination, determinant, ellipsoid and width lemmas are isolated adaptations of the project's generic mathematics in a separate namespace. For example, [Cut](../../RationalEAH/Cut.lean) proves its own central-cut and volume facts using Mathlib. It has no dependency on the fixed-point paper's geometry or termination proof. The original 633 modules remain byte-identical to the binary-machine checkpoint. Only adapters translate between namespaces, coordinate orders and packet layouts.

## Ordinary rational LP

Fix finite sets $I,J$, rational $c_i,V_{ij}$ and a permitted face $S\subseteq I$. The only optimization primitive in [Faces](../../RationalLP/Faces.lean) minimizes
\[
  c^\top w,\qquad w\ge0,\quad {\bf1}^\top w=1,\quad V^\top w=0,\quad
  w_i=0\quad(i\notin S).
\]
The data returned by `Solver` have two cases.

* `Outcome.opt` gives the exact rational optimum $\beta$, a rational minimizer and proofs of feasibility and minimality. The dual statement is $\exists x,\ \beta\le c_i+V_i x$ on $S$.
* `Outcome.empty` proves infeasibility and $\exists x,\ 0\le c_i+V_i x$ on $S$.

Both existential dual statements live in `Prop`. The algorithm never reads a dual coordinate. The first follows from ordinary LP strong duality with the sign of the unrestricted multiplier chosen as displayed. For the second, $S=\varnothing$ is immediate. Otherwise zero lies outside the compact convex hull of the allowed $V_i$. Strict separation gives a common direction of strictly positive dot product. Scaling it offsets all negative costs. Thus a standard rational LP implementation supplies these contracts independently of any game. Reals in the specification quantify over every feasible competitor. Only rational data, a status and rational output fields are used for execution.

**Recovery.** [`recover`](../../RationalLP.lean) starts with the reported optimum and visits each column in a supplied order. It deletes the column exactly when optimization on the smaller face is feasible with value at most $\beta$. Equality is accepted. Since the face only shrinks, every previously failed deletion still fails at the end. The [`swept` invariant](../../RationalLP/Faces.lean) proves both assertions for an arbitrary traversal. If the remaining optimum had dependent columns $(1,V_i)$ on its positive support, [`Law.eliminate`](../../RationalLP/Law.lean) would give a law on strictly fewer columns with the same balance and no higher cost. This contradicts a failed deletion. The final direct solve therefore returns a basic optimum on at most $|J|+1$ positive slots. The selected face has no unused slot, so its feasible optimum is unique. The order resolves ties independently of the solver's choice of intermediate minimizers. With one visit per column there are $|I|+2$ ordinary optimizations counting the initial and final solves.

**Widths.** Write `Short w` for a numerator of absolute value at most $2^w$ and a positive denominator at most $2^w$. Let $a=|J|$, $k$ be the support size, $w$ the coefficient width of $V$ and $z$ that of $c$. [`vertex`](../../RationalLP/Vertex.lean) uses the Gram matrix of $(1,V_i)$ on the support, clears denominators and applies Cramer's rule. Put
\[
 b=a(2w+1)+1,\qquad D(k,b)=bk^2+k^2+bk.
\]
[`chosen_width`](../../RationalLP.lean) gives $k\le a+1$ and width $2D(k,b)$ for each final coordinate. [`value_width`](../../RationalLP.lean) gives an optimum scalar width of $|I|(2D(k,b)+z+1)$ for some $k\le a+1$ on **any** feasible face. Only the feasibility status and scalar value are read before the final direct solve. No bound on every possible rational point of an optimal face is used. A value-only API suffices for the tests. A full-output implementation can also use the polynomial-size replies of a specific polynomial-time LP algorithm.

## Rational EAH

The standalone input is a nonempty rational product box $P=[l,h]\subseteq[-2,2]^n$, $n\ge1$, and a rational half allowance $0<\eta\le1$. Degenerate intervals are permitted. A legal callback at rational $q\in P$ returns a rational row $r(x)=c+g^\top x$ with $r(q)\le0$ and $|g_i|\le2$. All slots are chronological, including repeats. Use
\[
 R=3\sqrt n,\quad \nu=\eta/(4n),\quad
 N=\left\lceil2n(n+1)\log(R/\nu)\right\rceil+1.
\]
The proof uses $N$. For a fee denominator $D$, the program uses integer fuel $T(n,\lfloor\log_2 D\rfloor+1)$, where
$T(n,w)=2n(n+1)(4+2n+w)+1$.
[`capped`, `enough`, `seek_ok`](../../RationalEAH/Budget.lean) prove that $N\le T(n,w)$ whenever $D\le2^w$ and that exhaustion is unreachable in a live session. There is no logarithm of a real in the executed test.

1. Start with the affine image $e=c+AB_2$ given by $c=0,\ A=RI$. Store rational approximation rules for the entries. At any time let $C$ be the set of box points with every submitted payoff at least $2\eta$.
2. Obtain $z_i$ by taking the center approximation at denominator $d=32nD$ and flooring it onto $d^{-1}\mathbb Z$. [`raw_ok`](../../RationalEAH/Grid.lean) gives $|z_i-c_i|\le2/d\le\nu/4$. Take the first coordinate with $z_i+3\nu/2\le l_i$ or $h_i+3\nu/2\le z_i$. If there is one, cut in direction $+e_i$ or $-e_i$ respectively, and repeat. Equality takes the cut. Otherwise return the exact coordinate clamp $q=\min(h,\max(l,z))$.
3. Append the received row. Check $C\ne\varnothing$ by the rational LP below. On infeasibility return the recovered law immediately. Otherwise cut in direction $g$ and resume step 2. A zero gradient necessarily terminates on the infeasible branch.
4. In a cut with direction $g$, set $v=A^\top g,\ u=v/\|v\|_2,\ t=1/n$. Set $\alpha=1$ for $n=1$ and $\alpha=\sqrt{1-t^2}$ otherwise. The update is
\[
 c'=c+A\frac{t}{1+t}u,\qquad
 A'=A\,\alpha^{-1}\big(I+(\alpha/(1+t)-1)uu^\top\big).
\]
These formulas specify the values represented by the rational evaluator. [`update_tracks`](../../RationalEAH/Proxy.lean) connects that evaluator to [`advance_spec`](../../RationalEAH/Cut.lean). All decisions in steps 2 and 3 are rational.

**Feasibility and sparse output.** [`rhs`, `coeff`, `can_iff`](../../RationalEAH/Linear.lean) form one affine inequality $r_i-2\eta\ge0$ per slot plus the $2n$ box faces $x_j-l_j\ge0,\ h_j-x_j\ge0$. Optimize the constants over balanced probabilities on these inequalities. A nonnegative minimum or an empty LP gives a feasible $x$ by the dual statements above. A negative minimum proves impossibility by averaging. In this case [`alternative`](../../RationalLP.lean) prunes the minimizer in slot order, then lower faces, then upper faces. The total row weight is positive because both face families are nonnegative throughout the box. Throw away the face weights and divide by the exact sum of the row weights. The resulting law has expected payoff at most $2\eta$ everywhere on the box. See [`fraction_pay`](../../RationalEAH/Ratio.lean) and [`normalized`](../../RationalEAH/Protocol.lean). Its support has size at most $n+1$. [`fraction_short`](../../RationalEAH/Width.lean) bounds the width after division even for a very small positive row weight.

**Retention and termination.** Every feasible $x$ retains its full sup-norm cube of radius $\nu$ inside the ideal ellipsoid. Initially each coordinate in such a cube has absolute value at most 3. A side cut separates the ideal center from the entire box by at least $\nu$. Otherwise $\|q-c\|_\infty\le2\nu$. The row at the ideal center is at most $4n\nu=\eta$. A point of the retained cube has payoff at least $2\eta-2n\nu=3\eta/2$. The [row and side proofs](../../RationalEAH/Steps.lean) therefore retain the proper half of the ellipsoid through its ideal center. Its absolute determinant contracts by a factor at most $\exp(-1/(2n+2))$ at each cut. A live session has $C\ne\varnothing$, so containing a retained cube gives $|\det A|\ge\nu^n$. At $N$ cuts these estimates contradict each other. [`Live.room`](../../RationalEAH/Volume.lean) proves strictly fewer than $N$ cuts at every waiting state, with no more prior rows than cuts.

**Standalone theorems.** [`query` and `rational_game`](../../RationalEAH.lean) use the size convention $H=1024+n+w+b+T(n,w)$ when the opening has width $w$ and the returned rows at the requested centers have width $b$. Each center lies in the box, has width $w+n+6$ and is independent of the incoming row widths for that bound. Each normalized mass has width at most $H^7$. LP slopes have width at most $H$ and constants at most $2H+2$. For a legal callback [`counted`](../../RationalEAH/Count.lean) proves termination with the same result for the uninstrumented and counted programs. With $m$ chronological rows the program uses exactly $m\le N$ callbacks and $2m+2n+1$ ordinary LP solves. There is one solve per row and only the last row uses $m+2n$ deletion tests and one final solve. Each LP has at most $m+2n$ columns and $n+1$ equality rows in addition to sign and face restrictions. A client may end early on finding a fixed point. The verified one-step rules [`begin_ok`, `exchange_ok`](../../RationalEAH/Protocol.lean) cover arbitrary adaptive response histories, including such unfinished sessions.

## Bit implementation

This section distinguishes the bounds proved about the mathematical program from the implementation argument that turns them into a time bound. The only mathematical oracle in this section besides the map is exact rational LP. The elementary algorithms use binary integers.

### Rational approximation rules

A `Wire` is a rational approximation function. The [`Names` invariant](../../RationalEAH/Arithmetic.lean) bounds its error at every positive integer request $d$ by $1/d$. Literal values are rational. Each internal gate first promotes $d$ to $D'=2^{\lfloor\log_2 d\rfloor+2}$, then floors its local result to a multiple of $1/D'$. Since $2d\le D'\le4d$, internal error $1/D'$ and final flooring error $1/D'$ fit together. The following table gives the requested child denominators and the rational operations before that last flooring.

| Gate | Child requests | Operation |
|---|---|---|
| Sum or difference | $2D'$ | Add or subtract |
| Product of $a,b$ | $D'(h_a+h_b)$ with $h_a=\lceil |a(1)|\rceil+2$ | Multiply |
| Square root with $\sqrt{x}\ge 1/B$ | $2D'B$ | With child $q$, compute $\lfloor\sqrt{\lfloor \max(0,q)(2D')^2\rfloor}\rfloor/(2D')$ by integer square root |
| Reciprocal with $x\ge 1/B$ | $D'B^2$ | Invert $\max(1/B,q)$ |

[`Names.times`](../../RationalEAH/Arithmetic.lean) bounds the two telescoping products using $h_a,h_b$. [`root_approx`, `Names.root` and `Names.reciprocal`](../../RationalEAH/Root.lean) bound the integer-root error, the perturbation of the square root using the sum of the two roots, and the reciprocal perturbation using the lower bound on both denominators. Matrix dot products use the explicit recursion [`total`](../../RationalEAH/Matrix.lean). These operations require no comparison of algebraic reals. All floors apply to rationals and all equality decisions made by the algorithm are exact.

**Conditioning.** The [`extent` and `conditioned` lemmas](../../RationalEAH/Condition.lean) use the two retained points $x\pm\nu e_i$ to show $\|A^\top g\|_2\ge\nu |g_i|$ for every $i$. For a nonzero component, $|g_i|\ge1/\mathrm{den}(g_i)$. Therefore the normalization guard
\[
 B=4n\,\mathrm{den}(\eta)\sum_i \mathrm{den}(g_i)
\]
suffices. This is positive and has at most $3+2n+w+b$ binary digits by [`guard_small`](../../RationalEAH/Resources.lean). The other roots and inverses use $B=1$ for $\sqrt n$ and $B=2$ for the transverse factor $\alpha\ge1/2$. The guards pertain only to numerical evaluation of the ideal cut. In particular no rational box boundary or payoff coefficient is perturbed.

### A polynomial bit implementation of the service

Here is an explicit evaluation strategy for the pure functions, including why it avoids exponential recomputation. Use a table of **shared gates** with integer child addresses. Keep the identities of a cell's operands when a child is reused. For example, create the direction and its norm once per cut, then reuse them throughout the matrix products. Building the table in dimension $n$ takes one row of $O(n)$ gates per dot product, $O(n^2)$ entries and $O(n^3)$ gates per cut. This follows by expanding `project`, `directed`, `expand` and `update`. Each summand uses one product and one addition, each `expand` entry uses fewer than 16 additional arithmetic gates and literals, and the normalized vector uses one shared root and reciprocal. Even allowing fresh scalar constants within each entry, $128(n+1)^3$ new gates per cut, including the one-time initialization, suffices. Set $K_g=128(H+1)^4$ as a bound during one session.

The [growth proof](../../RationalEAH/Growth.lean) bounds all entries of $c,A$ after $t$ cuts by $(8n)^{t+1}$. Each stretch coefficient has absolute value at most 4. The bound [`live_size`](../../RationalEAH/Resources.lean) gives a logarithmic size of at most $(3+n)T(n,w)$ at a live shape. Write $U=2^{(3+n)T(n,w)}$. In the calculation of the next shape, a partial projected dot product has magnitude at most $2nU$, and its accumulated squared norm is at most $n(2nU)^2$. The inverse norm is at most $B$. Direction components have magnitude at most 1. Matrix product partial sums have magnitude at most $4nU$. The center update has magnitude at most $(1+n)U$. Literal denominators in the initialization and the axis and displacement factors are bounded by polynomials in $n$ apart from the supplied rational data. These estimates and the guard bound allow $W=32H^2$ as a simultaneous upper bound on the logarithmic magnitudes of the exact intermediate values and on literal bit widths, with room for a sign.

The [precision lemmas](../../RationalEAH/Resources.lean) bound $h_a\le 2^{W+2}$ for a named value bounded by $2^W$. Each dependency in the table increases the logarithm of a request by at most $2W+8$, including promotion. The initial query denominator is at most $2^{5+n+w}$. An additional request for a product's height starts at 1. Along a dependency path the multipliers compose by `path_size`. Thus
\[
 Q=2H+(2W+8)(K_g+1)
\]
bounds all request bit lengths and promoted denominator bit lengths. At each nonliteral gate the answer depends only on the promoted denominator $D'$. **Cache by gate address and exponent of $D'$**, including height requests. This is exact because `gate` uses $d$ only through `precision d`. A table of at most $K_g(Q+1)$ cached results suffices even if there are exponentially many paths. This caching rule is important. Naively expanding the Lean function as a tree would not justify a polynomial bound.

A stored approximation is an integer multiple of $1/D'$ with magnitude at most $2^W+1$. Its numerator and denominator use $O(Q+W)$ bits. A gate uses a bounded number of additions, multiplications, divisions, comparisons and floors before it trims again. A product, an unreduced quotient, a cross product in a comparison or the input to integer square root uses $O(Q+W)$ bits, since each combines only a bounded number of these operands. Use long arithmetic, Euclidean reduction and binary search for the integer square root. For a concrete conservative bound set $S=K_g(Q+1)+1$ and $L=Q+W+H$. Each request can be evaluated with $O(S)$ cache visits and constant-degree local fan-in. A sequential table scan costs $O(SL^2)$ bit steps including address comparisons, and the local scalar work costs $O(L^3)$ by schoolbook arithmetic. The recursion stack has at most $K_g$ entries. Even discarding the cache after each of at most $H+1$ center tests gives $O((H+1)S^2 L^3)$ bit steps. Index generation, copying rows, storing a stack and scanning for the first violated coordinate fit this bound. The normalized LP reply uses at most $H$ rational weights of width at most $H^5$ before summation and $H^7$ after division. Cumulative products clearing at most $H$ denominators add their bit lengths. The same conservative bound covers this postprocessing.

A face restriction is implemented by deleting columns or setting their variables to zero. Each EAH LP has $O(H^2)$ rational entries of width $O(H)$ and $O(H)$ face flags. If $\mathcal L(s)$ bounds the bit time of a chosen ordinary LP implementation on $s$ input bits, the extra work is at most $(2m+2n+1)\mathcal L(O(H^3))$ plus the preceding polynomial, excluding the client's work responding to centers. The signed LP uses the same reduction with $m+2$ solves on its original data or column subsets. The standard external result here is deterministic polynomial-time optimization and feasibility for explicitly encoded rational linear programs, for example Schrijver, *Theory of Linear and Integer Programming*, Chapter 13. Exact signed and EAH output sizes follow independently from the recovery lemmas. A solver of arbitrary running time is sufficient for correctness only.

This argument provides an implementation of the functions used in the adapters. It is a mathematical bit-time argument for the shared table and LP implementation. The formal counter theorem covers actual solves and callbacks. The lower-level transition proof in this repository applies to the four-tape **client** and charges external service steps separately.

## Application to the two controllers

* [`basic_ok`](../../Machine/RSLP.lean) reads the signed packet's column count, dimension, matrix and cost in order. The permutation and inverse permutation preserve the averages. Independence transfers along the injection on positive supports. Thus every feasible signed request gets an exact basic optimum. There is no new numerical modification of its tangent LP.
* [`headers`, `center`, `cut`](../../Machine/RSFields.lean) translate the box, allowance and row into the specified register order. The width table implies $W_i H_{\rm board}^6\le W_{i+1}$ already at level zero. A center fits the next opening level. The normalized masses fit the next row level. In these checks the board size bounds both dimension and the draft cap.
* [`deliver`](../../Machine/RSFinal.lean) preserves every submitted move identity. Only mathematical slots past the transmitted prefix have zero padding. The transmitted result is a tag and exactly one mass per submitted slot. [`turn_ok`](../../Machine/RSDialog.lean) applies `exchange_ok` on the actual stored history with one new legal row. This step works for every choice of the client's earlier map answers.
* [`service`](../../Machine/RSPorts.lean) uses two optional records, each containing a rational window, a list of rational rows and the rational proxy. A coarse opening replaces the outer record. A fine opening replaces the inner record. Each row advances or closes only its own record. Map and signed LP calls leave both unchanged. A completed game clears its own record. [`backend`](../../Machine/RSAdapter.lean) constructs `Games.Sessions` for every board, epoch, coordinate order and pending outer request. `paused` establishes map preservation directly. A new outer opening needs no assumed initial invariant.

For clarity, the public quantifier order in [RSResults](../../Machine/RSResults.lean) is given below. The definitions of `Certified` and `Rounds` fix the exact transition and query meanings. The [public output](validation/main-results.log) gives the elaborated Lean signatures.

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

Here `x.d` is the dimension, `x.eps` the input tolerance and `x.p` the rational exponent. The problem records require a nonexpansive cube map and $0<\varepsilon\le1$ in the respective branch. Fix a rational $p>1$ before choosing the cutoff. The specialization uses level zero. The proof gives no uniform degree as $p\downarrow1$. Both the LP solver and the query function are quantified after the machine. The starting session state is `(none,none)`.

[`Rounds`](../../Machine/RSPorts.lean) requires exactly $d$ reply coordinates equal to `One.Paper.snap b` of the map at the received rational point, for every valid $d$-tuple and precision $b$. Half ties go down. The controller can send a rounded copy of the argument. The query function has no access to session state. The assumed ability to resolve exact half ties is part of the map oracle. This result makes no computability assumption about obtaining such ties from a bare real name.

[`Certified`](../../Machine/MTLowering.lean) gives the answer of the actual online run, its request bounds, an `OnlineRun` for the same chronological service exchanges, the local bound $r(1+r)^c$ and a polynomial bound in the input word length. Dimension is represented in unary. Numerical fields are in binary. For tolerance $2^{-b}$ this gives a polynomial in dimension and $b$ for each fixed exponent. For general rational tolerance the bound includes its actual binary encoding length. [`Certified.payload` and `withServices`](../../Machine/MTServices.lean) include both directions of traffic, output, and one additional service time per exchange. Legal openings and rows have polynomial lengths and word widths by `Charge.Measured`. In particular `SimSite` and `SimTrial` prove that the requested map **precision as a number** is bounded by the controller cutoff. The session parameters in the bit argument are consequently polynomial in the input length. The two suspended records only double the space bound. Taking the polynomial per-exchange estimate above as the implementation bound in `withServices` yields a polynomial bit-time algorithm relative to the rounded map, after applying the standard LP theorem. This last implementation step is on paper. No successful execution or EAH conformance assumption is needed by either Lean endpoint.

**Numerical changes.** The approved half-step rank in the signed algorithm and the finite rounded reward are unchanged. The expert space remains the full interval. Its piecewise-constant densities and their integrals remain exact. Queries, quantiles, partitions, logical boxes, feature tables and controller updates are the same as in [the previous simulation](SIMULATION.md). The private EAH strategy here checks feasibility after each row and evaluates ideal shapes by rational error-controlled gates. It replaces the earlier proposed determinant-test and rounded-matrix **implementation of the service**. It uses exactly the existing protocol and error threshold.

## Reproduction

From `lean/` use Lean 4.24.0 with Mathlib `f897ebcf72cd16f89ab4577d0c826cd14afaafc7`. Run `sh check-services.sh` to create two isolated builds. One copies only the LP library and its inspection file, the other copies both libraries and the EAH inspection file. The only linked directory is the pinned external package cache. [The import audit](service-audit/audit.py) checks the closure and all declared inspections. Each library can also be built in the workspace by `lake --wfail build RationalLP` or `lake --wfail build RationalEAH`.

For the complete integration run `sh check.sh`, `sh examples.sh` and `sh examples-density.sh`. The integration comparison uses the saved prior archives. The independent service validation requires none of them. The original paper and both review sources retain their recorded hashes.

* [Isolated LP build](validation/RationalLP-build.log) and [91 checks](validation/RationalLP-axioms.log)
* [Isolated EAH build](validation/RationalEAH-build.log) and [200 checks](validation/RationalEAH-axioms.log)
* [Clean integrated build](validation/clean-build.log), [public signatures](validation/main-results.log), [combined inspections](validation/axioms.log), [audit](validation/audit.log), [source pins](validation/sources.sha256) and [archive pins](validation/archives.sha256)
