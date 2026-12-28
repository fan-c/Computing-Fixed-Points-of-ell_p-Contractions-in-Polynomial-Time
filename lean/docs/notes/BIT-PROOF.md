# Binary bounds and implementation appendix

Read the [algorithm changes and scope](BIT-COMPLEXITY.md) first. The section on EAH describes how to supply the external service at polynomial bit cost.

## Proof of the numerical changes

### Signed rank

Let $A_j(v)=Z_jD_j(v)$ and drop $j$. Feed the existing equal-mixture rank routine the auxiliary CDF
\[
  \widetilde D(x)=\frac{(s-Z)x+2A(x)}{s+Z}.
\]
It is continuous piecewise affine and nondecreasing, with endpoints 0 and 1. Its rank $(x+\widetilde D(x))/2$ is precisely $\psi$. In particular the inverse remains 2-Lipschitz. The previous homotopy theorem and failure coverage apply to this CDF unchanged. With $x=\psi^{-1}(\operatorname{clip} z)$ the proxy program still computes $(\widetilde D(x)+Y(x))/2=\operatorname{clip}z+(Y(x)-x)/2$. The controller continues to update the **true** $U$, with $Z'=Z(1+D(I))$, where $D(I)$ denotes interval mass. Since $Z\ge1$ and $Z\le s\le 3Z/2$, the true interval mass is at most $5\widetilde D(I)/4$. The total interval mass on failure is therefore at most $5/16$. The same potential gains at least $\log 2-5/16>1/3$. The original round count and final error budget survive. See [BitRank](../../Machine/BitRank.lean) and [BitSigned](../../Machine/BitSigned.lean).

Write $H_0=h^{-1}=16384d^2\Lambda^2$. After $t$ failures all unnormalized slopes are $2^k$ for $0\le k\le t$, and $1\le Z\le2^t$. Suppose all marks are on denominator $E$. Then so is $Z$, and $A$ evaluated on denominator $Ef$ lies on denominator $Ef$ for any positive integer $f$. On a piece starting at $u$, a rank target $y$ solves
\[
  (2s+2\cdot2^k)x=2(s+Z)y-2A(u)+2\cdot2^k u.
\]
For **all** clipped lattice targets simultaneously a common denominator is
\[
  E'=EH_0\prod_{k=0}^{t}(2s+2\cdot2^k).
\]
Each new factor is integral, at most $2^{t+3}$. The old denominator occurs once. With $T$ rounds use the coarse width $T[H_0+(T+3)(T+1)]$. The multiplier $H_0$ is a value-polynomial dimension parameter, so its use in place of $\log_2 H_0$ is harmless. Keeping the original coefficient $s=Z$ would introduce factors involving the previous denominator. This argument would lose its additive recurrence. No lower bound on the complexity of that unmodified variant is asserted. [BitRankScale](../../Machine/BitRankScale.lean) and [BitSignedSize](../../Machine/BitSignedSize.lean) prove the invariant and the point bound.

The pool has $m=2d(d+1)$ columns at most. Each step has $d+1$ equality rows including normalization, plus nonnegativity. The candidate coordinates are in $h\mathbb Z$, have absolute value at most $Kh$, and the signed powers have integer exponents between $-K$ and $K$. Preserve all moments, ratios and the tangent objective exactly. The time $\lambda_k=1-(1-h/(2d))^k$ is computed from $k$. The **balance matrix** depends on these lattice points, the bounded rank table, time and the rounded replies. Its size is independent of the previous objective, even when that objective involves the previous masses.

For a basic law, restrict the augmented columns $(1,v_i)$ to the positive support. Their Gram matrix $G_{ik}=1+\sum_j v_{ij}v_{kj}$ is invertible and $G\mu=\mathbf1$. For an $n$-square matrix of width $w$, one product over all $n^2$ denominators clears every term in the determinant. The magnitude is at most $n!\,2^{nw}$. A determinant width is $wn^2+n^2+wn$. Cramer's rule for $G$ bounds every new probability using only the balance widths. This is the second essential reset. [BitDet](../../Machine/BitDet.lean), [BitBasic](../../Machine/BitBasic.lean) and [BitMatrix](../../Machine/BitMatrix.lean) prove it, including zero entries. A lexicographically least optimum works, as does any fixed basic minimizer. Coincident labeled columns are covered by [distinct_sites](../../FixedPoint/OpColumns.lean).

### Finite reward

Use the exact budget of the rational note with $M$, $L$, $R=1/\rho$, $N=LR$, and the existing padded coarse addresses. The same constraints imply
\[
 d(n_c+2)/N\le1/12+1/48=5/48
\]
using $N\ge96d$. The excluded half costs $1/2$ and the residual term at most $1/8$. Thus the raw total expectation is at most $35/48$. Upward rounding raises it by at most $1/64$ in total, still below $3/4$. Coverage is preserved pointwise and each multiplier is at least one. The potential proof uses exactly these two inequalities, so no extra residual loss or rounds are required. See [BitReward](../../Machine/BitReward.lean) and [BitGame](../../Machine/BitGame.lean).

Let $H$ be the finite size cap below. Explicitly keep the unnormalized heights. At time $t$ a common denominator is $C=(128d)^t$. A multiplier has numerator $128d+\lceil64d\,r_j(v)\rceil$. The bound $r_j(v)\le2+4/\mu$ gives $0<CU_j(v)\le 2^{(H+9)t}$. The actual ceiling counter fits in $H$ bits of magnitude plus one. Thus the next round never inherits products of arbitrary LP denominators. The normalized density can be computed by exact division when needed.

Let $E$ clear the marks. All piece masses have denominator $EC$. To invert a rational cumulative fraction with denominator $U$, multiply the target by the total mass, subtract the prefix mass and divide by the open-piece height. A single denominator for every such quantile is
\[
 E U \prod_{\text{open pieces }k} (C U_j|_k).
\]
Use $U=2N 2^M R^H$. This clears $k/N$, $1/2$, $k/R$ and the offsets $2^{-M}(1+1/R)^k$ for $k\le H$. It covers the full exact mark list, including the coarse median shifts. There are at most $H$ pieces. At most $1+2H+H^2+(H+9)H^2$ bits are added to the mark denominator each round. These products certify width only. The algorithm scans the stored pieces, never a denominator-sized grid. See [BitQuantiles](../../Machine/BitQuantiles.lean), [BitMarks](../../Machine/BitMarks.lean) and [BitSheet](../../Machine/BitSheet.lean).

## Binary model and the two bounds

Let $i$ bound the signed-numerator magnitude exponent and positive-denominator exponent of each input rational, in lowest terms. In other words both magnitudes are at most $2^i$. One can always take the combined input length in bits. `Short.ofCode` and `encode` in [BitEncoding](../../Machine/BitEncoding.lean) relate this convention to canonical binary words. Dimension is an explicit parameter, as it must be for a vector-valued query or output. The discount is derived exactly from $d,\varepsilon$.

| Quantity | Signed | Fixed finite $p>1$ |
| --- | --- | --- |
| Oracle precision $B$, $\Delta=2^{-B}$ | $\mathrm{DL}\max\{16d/[h(1-\lambda_K)],16d/\varepsilon_o\}\le 4+2K+\Lambda$ | $\mathrm{DL}(16d^2/\mu)$ with $\mu=(\gamma/2)(\varepsilon/8)^{\lceil p\rceil}$ |
| Controller size $H$ | $1024+8(d+\Lambda+K+T+B+m+1)$ | `Tariff.Finite.capacity`, with $H\le X^{18\cdot401/\tau}$ |
| Initial size padding $s$ | $i+2(T[H_0+(T+3)(T+1)]+T)+H_0+K$ | $i+H(1+2H+H^2+(H+9)H^2)+H(H+9)$ |
| Local arithmetic and callback reservation $n$ | $H^{50}$ | $H^{100}$ |
| Map and LP limits | $T(Km+d+1)$ evaluations and $TK$ basic LPs | At most $X^{18\cdot742/\tau}$ evaluations, $X^{18\cdot744/\tau}$ LPs. Columns and rows bounded by $X^{18\cdot368/\tau}$ and $X^{18\cdot369/\tau}$ |

Here $\mathrm{DL}$ is ceiling binary log for inputs at least one. In the signed column $\Lambda=\mathrm{DL}(128d^2/\varepsilon^2)$, $K=32768d^3\Lambda^3$, $T\le 3d\Lambda+1$, $m=2d(d+1)$. In the finite column $\tau=\min(1,p-1)$, $\Lambda=\mathrm{DL}(2d/\varepsilon)$ and $X=dp\Lambda/\tau$. The limits refer to the original mathematical calls. Basic LPs may be implemented by polynomially many ordinary solves. `fromSolver` uses at most $m+1$ for the signed primitive. The fixed-$p$ statement is polynomial in $d,i,\Lambda$. The precision bound uses the margin, with $\gamma=\varepsilon/(8d)$ in this branch. In the signed branch $\gamma=\varepsilon/(4d)$, $\varepsilon_o=\gamma\varepsilon/16$ and $h=1/H_0$. The dependence on $1/\tau$ is essential to this analysis.

**Map contract.** Given a rational point in the cube, supply each true coordinate rounded to the nearest multiple of $\Delta$ with half ties down. Setting the Boolean to true first rounds the transmitted copy in the same way. It is always the unmodified point that appears in the games, labels and residual. Nonexpansion gives total coordinate-norm error at most $2d\Delta$. The public programs use this precise oracle convention, even when the real map happens to be rational. This avoids any assumption on arbitrary exact output length. Exact nearest rounding is an oracle specification. In general it cannot be derived from a weak Cauchy oracle at a tie. For a weak oracle, request absolute coordinate error $\Delta/4$, clip, then round the answer. The error is at most $3\Delta/4$ per coordinate before the input-copy allowance. This fits the same mathematical device tolerance. That last replacement is a consequence of the error proof, outside the specific nearest-reply program signatures.

**LP contract.** All inputs are rational words. The signed device receives the actual balance matrix, objective and proof of feasibility. Return any exact basic optimum with a fixed tie rule. No probability is rounded. Use the usual polynomial-time rational LP theorem (for example Schrijver, *Theory of Linear and Integer Programming*, Chapter 13). A basic optimizer can be obtained by optimizing successive coordinates on the optimal face. For a lexicographic tie, select a vertex of each nested face. Every vertex of a face is a vertex of the original polytope, so the new coordinate equalities have polynomial length in the initial data. One original optimum value is a dot product with such a vertex. This also justifies the objective cutoff in the support-reduction adapter. Lean proves the mathematical LP properties and the signed vertex width. It does not implement the polynomial-time LP backend.

**EAH contract.** Write $\eta=\zeta/2$. `Engine.play` receives the exact rational box and an actual response routine returning acceptance or an affine row nonpositive at its input. Every gradient coordinate has magnitude at most 2. For dimension $a$ the response budget is
\[
 m_e=\left\lceil2a(a+1)\log(12a^{3/2}/\eta)\right\rceil+1.
\]
Return a prior acceptance or saved responses with a rational law, support at most $a+2$ and expected payoff at most $2\eta$ everywhere in the box. The code uses the previous source convention of padded slots. Zero-mass copies have no effect on a sum, a support filter or the conditioned law. Both dimensions and both visit budgets are at most $H$.

The extra [Distribution](../../Machine/BitService.lean) property is quantified over *all* such games, without reference to a fixed point. At input rank $k$, centers must fit width $W_{k+1}$ independently of row length. If the supplied responses at those centers fit width $W_j$, every output mass must fit $W_{j+1}$. Every output slot must come from a legal center of the specified width. The contract on time separately requires at most $m_e$ visits, including repeats, and polynomial internal bit work on the serialized input and rows. `responseTime` pays the full allowance even for responses absent from the output. No choice of an arbitrary rational engine with unbounded centers is justified by this theorem.

### A rational realization of the service, on paper

**Historical option.** The [checked implementation](RATIONAL-SERVICE.md) uses rational evaluation of ideal centers and an LP test after each row. The following earlier rounded-matrix construction is independent of that implementation.

Here is a way to meet that stronger contract. This argument supplies implementation detail for page 7 of the finite note. The earlier real arithmetic ellipsoid formalization does not prove it. The logarithmic bound is a proof budget. An implementation stops on a determinant test and returns a compact support list, without evaluating a ceiling of a transcendental number or materializing its zero padding.

Put $\nu=\eta/(4a)$, start at $c=0$, $A=9aI$, and represent the ellipsoid by $c+A^{1/2}B_2$. If a center violates a side by at least $\nu$, cut inward at the center. Otherwise project coordinatewise into the box and make the callback there. A zero gradient already gives a pure law. For any other returned row keep the side through $c$ in the direction of increasing payoff. If one box point had payoff at least $2\eta$ on every recorded row, its radius-$\nu$ ball would survive. Indeed changing any point by $\nu$ in sup norm changes a row by at most $2a\nu=\eta/2$. The clipped center incurs at most the same loss. The side cuts preserve that ball too. The initial radius $3\sqrt a$ suffices even for degenerate boxes.

For $a=1$ bisect the interval exactly. For $a\ge2$, normalize the chosen normal $v$ in sup norm, set $w=Av$, $t=v^\top Av$. The exact central cut has
\[
 c_* = c+\frac{w}{(a+1)\sqrt t},\qquad
 B_*=\frac{a^2}{a^2-1}\left(A-\frac{2ww^\top}{(a+1)t}\right).
\]
Its containment follows from the axial quadratic inequality on page 7. In particular $A/4\preceq B_*\preceq 2A$. The log volume ratio is at most $-1/(2a)$. With $z=1/a$, expanding the exact log ratio gives $-\sum_{k\ge0}z^{2k+1}/[(2k+1)(2k+2)]$.

For cut number $u\ge1$ use $\xi=1/(64a^3)$ and choose a dyadic mesh $\Delta_u\le 4^{-u}\xi/(16a)$ by doubling the inverse until sufficient. This mesh is local to the opaque subroutine. Bound the center displacement from approximating $1/\sqrt t$ by $\xi/2$ in the $B_*$ norm using squared comparisons and relative error $a\xi/2$. Round the center to this mesh. Its additional displacement is at most $\sqrt a\,\Delta_u 2^u\le\xi/2$ since $\lambda_{\min}(B_*)\ge4^{-u}$. Round the symmetric entries of $(1+\xi)^2B_*$ on the mesh and add $a\Delta_u I$. The rounding matrix has spectral norm at most $a\Delta_u$. The resulting shape lies between $(1+\xi)^2 B_*$ and $(1+\xi)^4 B_*$. This pays for both changes. The log volume ratio is at most
\[
 -1/(2a)+2a\xi\ \le\ -1/(2(a+1)).
\]
The new shape lies between $A/4$ and $4A$, proving the eigenvalue bounds by induction. The sup-normalization gives $4^{-u}\le t\le9a^2 4^u$. Hence polynomially many bit operations suffice for the squared comparisons. Stored center and shape entries have $O(u+\log a)$ bits of magnitude and fractional precision. Each callback coordinate is a center entry or an exact input face. A large row denominator enters only the local rational calculation followed by rounding, never the precision rule for the next center.

Stop once $\det A<\nu^{2a}$. The contraction reaches this strict inequality within $m_e$ cuts. The surviving-ball argument excludes a common point of payoff $2\eta$ on all rows. Thus the dual of the finite max-min LP supplies the desired law. An optimal basic dual uses at most $a+1$ response variables since normalization and gradient balance give $a+1$ equations, with nonnegative box multipliers. Its entries have polynomial bit length by the determinant bound on a nonsingular minor after clearing denominators. This proves the required independence of the center precision and the polynomial output-width condition for sufficiently large fixed rank exponent. The compact list can use a fixed deterministic order. Zero padding in Lean repeats a saved record and contributes zero to every weighted sum. The inner extraction uses weighted sums, and outer conditioning deletes zero records before forming a conditional law. Equivalently restrict to the support using `Law.sum_support`. A concrete engine can place positive records first and leave the unused suffix implicit. The exact requested call ceiling need never be used as a loop index by the physical implementation.

## From the source to binary cost

For fixed nonnegative rank exponent $r$ and backend exponent $c$ put
\[
 W_k=(H^{104}+s+2)^{(r+3)^k},\quad W=W_{32},\quad
 N_*=(H+1)(4n+4),\quad V=16(W+N_*+10),\quad L_*=N_*V+1.
\]
These are proof bounds. They need not be computed or used to pad a physical tape. A rational register is reduced after each operation. Its signed numerator and positive denominator have magnitude at most $2^W$. One numbered record with delimiters fits $V$ bits. The integer intermediates in cross multiplication, sign comparisons and fraction addition need at most $2W+1$ magnitude exponent. Euclid's algorithm takes at most $2V$ divisions because the positive remainder halves in two steps. We use the conservative schedule
\[
 \begin{aligned}
 C_{\rm visit}&=64(L_*+1)^3+1024(V+1)^4+(L_*+2)^{c+1},\\
 C_{\rm total}&\le(2n+H+4)C_{\rm visit}\\
 &\le(H^{104}+s+2)^{(r+3)^{32}(40+9c)} .
 \end{aligned}
\]
The first term allows complete sequential sweeps with a double loop over positions, the second allows schoolbook multiply, long division and normalization. The last term allows a polynomial primitive invocation on the serialized record. An evaluation oracle charges writing the request and reading the bounded reply. No claim concerns the work needed to compute an arbitrary real map internally. The integer $c$ must cover the chosen uniform library. An arbitrary slower library is outside the machine claim. The above is a polynomial for fixed $r,c$. One may take $r=0$ in the signed case.

### Stored values and control

| Source operation | Width and visit argument |
| --- | --- |
| Initialization | [OpPlan](../../FixedPoint/OpPlan.lean) and [OpSetup](../../FixedPoint/OpSetup.lean) use the actual scalar inputs, integer counters and rational comparisons. [OpCounters](../../FixedPoint/OpCounters.lean) finds log thresholds by integer search. No algorithmic real log or arbitrary fractional power is needed. |
| Scalar expressions | [BitSteps](../../Machine/BitSteps.lean) gives width $w(k+1)^2$ for an expression with allowance $k$ over width $w\ge H$. The two power constructors in [OpModel](../../FixedPoint/OpModel.lean) also reserve the base cost times the exponent. Merely charging the multiplications would allow nested powers to hide word growth. The existing `Can` exponents absorb this reserve. [BitMeter](../../Machine/BitMeter.lean) counts loads, flags, integer conversion, reductions, partial powers and the selected branch. A floor or ceiling can use integer division. |
| Tables | [BitPlan](../../Machine/BitPlan.lean), [BitCells](../../Machine/BitCells.lean) and [BitMachine](../../Machine/BitMachine.lean) pass earlier references plus finite arrays of computed cells. A block of at most $H^{104}$ units takes one width rank. A restart or reset must exhibit the original field and its short representation together. The rank bound covers all old cells even after a reset. `Code.erase` recovers a source derivation. |
| Signed controller | [BitAxes](../../Machine/BitAxes.lean) stores true CDF values at knots and $Z$, then forms the auxiliary table. [BitTick](../../Machine/BitTick.lean) uses [OpPrices](../../FixedPoint/OpPrices.lean) for lattice powers, normalized moments and prices, pays for query copies and LP rows, and writes support tests. The previous cloud is replaced by a rank-6 cloud using the vertex theorem. [BitRestore](../../Machine/BitRestore.lean) recomputes the true CDF and exact normalization. [BitOuter](../../Machine/BitOuter.lean) returns to rank 1 after each failure. The whole program ends at rank 14. |
| Finite controller | [BitFine](../../Machine/BitFine.lean) uses the local interpolation and root search, sign loop, response and transmitted point. Each sign reset keeps one-bit values. [BitCoarse](../../Machine/BitCoarse.lean) connects the two games. The outer invocation goes from rank 2 to 14 and the inner from 6 to 11. The prior [conditioning](../../FixedPoint/OpCondition.lean) uses exact sums and ratios on positive support. [BitRefresh](../../Machine/BitRefresh.lean) computes all three terms and the rounded reward, [BitRebase](../../Machine/BitRebase.lean) verifies the new profile, and [BitController](../../Machine/BitController.lean) restarts at rank 1. The program ends at rank 18. |
| Input and service storage | [BitCache](../../Machine/BitCache.lean) bounds the returned centers, masses and response records, with allowance for aliases. [BitReport](../../Machine/BitReport.lean) reads the answer from the typed slots. `Job.certified` includes a finite rational serialization and record count. |
| Cost | [BitTape](../../Machine/BitTape.lean) proves the two-step Euclidean bound, access-sweep and per-event inequalities. [BitPolynomial](../../Machine/BitPolynomial.lean) proves the displayed total. Full signatures are in [the main log](validation/main-results.log). |

The following is the uniform implementation argument at the usual algorithmic level. Enumerate coordinates in order and finite products by nested counters. Keep consecutive arrays, with sorted marks and a subset represented by a mask plus a list of parent indices. A first occurrence, predecessor, support or conditional slot can be found by scanning the corresponding finite table. Compare rational values by cross multiplication. Coalesce equal marks only after the comparisons. A selected face or bracket uses its stored index and the paid test. Keep constant-order tuples for the feature coordinates, directions and variable labels. Tagged response data can point to their saved tables. A deterministic order resolves ties. Prefix arithmetic, power products and sums use streaming accumulators. Only a fixed number of nested game levels and a bounded number of width ranks occur. Chains of renamings may instead be stored as consecutive parent pointers and traversed by scanning the numbered slots. At most one traversal per live link and one comparison scan per candidate are needed for one retrieval or routing operation. A quadratic loop of complete tape sweeps covers these operations, including address comparison, using the serialized work region. An ordinary multitape schoolbook operation on $V$-bit operands uses a linear sequence of scans of length $O(V)$, also for long division by shift and subtract. Use the division bound above for gcd. There are two visits per reserved scalar unit at most, including loads and table writes. A query or basic solve has a nonzero reservation and a game invocation reserves the full callback tree. Input, output and branch dispatch fit the extra $H+4$ visits.

The mathematical construction gives a uniform polynomial-time oracle implementation of the stated numerical changes assuming the standard services. Verification of the translation of the index and address instructions of that implementation to an actual machine remains outside Lean. The `Job` theorem concerns only the specified source algorithms and their induced binary work allowance. It gives no automatic compiler from arbitrary Lean functions to polynomial-time programs.

## Exact correspondences

* Signed note lines 76–97 and 116–172 use the existing schedule, previous-cloud tangent, rank-space lattice and truncation. Lines 99–115 and 173–200 change only the rank mixture and the bound $1/4\mapsto5/16$ for the true update. The stopping test and final residual are unchanged.
* Finite note lines 94–178, 197–248 and 249–274 use the same rational power substitute, local simplex, exact quantile and geometric marks, EAH, Bang and reward formulas. The two update lines and the expectation estimate are adjusted as above. The source already retained the exact spans with repeated or invalid addresses aliased, omitting the optional bisections used to pad the note to exactly $n_C$ cells. [retained](../../FixedPoint/OpConventions.lean) proves both needed cell inequalities and the address bound. Zero-slope corner ties preserve the conditional value. These choices and solver ties need not produce identical exploratory paths.
* The [paper and review map](IMPLEMENTATION.md) distinguishes the approved rational substitutions from the earlier real drafts. The files `main.tex`, `overview.tex`, `macros.tex` and the two rational review notes are pinned in `audit.py`. The previous source snapshot is preserved in `source-c56ae35.tar.gz`.

### Reproduce

From `lean/` with the pinned Lean 4.24.0 and Mathlib commit `f897ebcf72cd16f89ab4577d0c826cd14afaafc7` available, run

~~~sh
sh check.sh
sh examples.sh
shasum -a 256 -c validation/sources.sha256
shasum -a 256 -c validation/archives.sha256
~~~

The tests instantiate the two statements symbolically on $x\mapsto1-x$, including the explicit finite-game hypothesis. They do not time an extracted program. The archive includes the exact reviewed PDFs, sources, source manifests and compiler logs.
