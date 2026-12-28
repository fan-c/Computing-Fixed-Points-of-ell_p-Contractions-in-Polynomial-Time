# Binary execution of the two rational controllers

## Result for review

Lean now proves **bounded execution of a concrete binary replay** of each controller. A single executable interpreter reads the instruction tape and the service records, calculates the scalar and table entries, checks the selected branch outcomes and returns the coordinates of the original certified point. It starts with the numerical input on the heap. The interpreter has no instruction for evaluating a Lean closure.

**Uniform polynomial-time oracle Turing computation remains open in Lean.** The instruction stream, returned records and output directory are built for the particular mathematical play. Their construction uses noncomputable definitions. In particular the interpreter does not yet generate the next request from the input and previous replies alone. The final section gives the exact remaining obligations.

The [signed](algorithm-review-rational-20261226/ell1-rational.pdf) and [finite](algorithm-review-rational-20261226/ellp-rational.pdf) analyses and [two refinements in the bit-cost checkpoint](BIT-COMPLEXITY.md) are unchanged in this extension. The signed rank map uses $s_j=\lceil2Z_j\rceil/2$ and exact interval doubling. The finite update uses $\widehat r_j=\lceil64d\,r_j\rceil/(64d)$ before multiplication by $1+\widehat r_j/2$. There is no additional rounding. The binary representation leaves weights, quantiles, boxes and LP data exact. The map device still rounds answers, and optionally the transmitted copy of the point, at the original precision.

## Checked statements

For a nonempty finite coordinate set $J$, let $d=|J|$. Both statements include the original nonexpansive cube self-map hypotheses in the input. `Short i x` bounds the magnitude of the reduced numerator and the positive denominator by $2^i$. The inputs include $0<\varepsilon\le 1$. The results are in [TMResults.lean](../../Legacy/TMResults.lean) with the complete signatures in [the public log](validation/main-results.log).

* `FixedPoint.TM.EndOne.signedReplay P L i r snapInput he c` takes `P : One.Input J`, `L : One.Paper.BasicLP` and `he : Bits.Short i P.ε`. It proves membership in the cube, $\|F(x)-x\|_1\le\varepsilon$, the signed coordinate width, the query and basic LP bounds, precision, the previous `certified` and `runsWithin` results, and `(signedImage P L i r snapInput he).Executes c`.
* `FixedPoint.TM.EndFinite.finiteReplay P O i r copy hp he h c` takes `P : Problem J` with $1<p<\infty$, `O : RatGame.Engine`, `hp : Bits.Short i P.p`, `he : Bits.Short i P.ε` and `h : Bits.Distribution (Bits.EndFinite.band P i r copy) O`. It proves membership in the cube, $\|F_0(x)-x\|_p\le\varepsilon$, the existing query, LP, row and column bounds, precision and capacity bounds, the previous two cost statements and `(finiteImage P O i r copy hp he h).Executes c`.

The caller supplies no trace, response-row memory, output witness or execution-time certificate. The two image definitions call `translate` on the specific `Bits.EndOne.job` and `Bits.EndFinite.job`. The choice of backend and its mathematical replies determines the play. The polynomial exponents require fixed $r,c$ and, on the second branch, fixed $p>1$. In particular this gives no uniform polynomial as $p\downarrow1$.

### Execution predicate

Write $H$ for the controller capacity and $s$ for its initial size allowance including $i$, as in the [parameter table](BIT-PROOF.md#binary-model-and-the-two-bounds). Put
\[
 n=H^{50}\ \text{or}\ H^{100},\qquad W=(H^{104}+s+2)^{(r+3)^{32}},
 \quad N=(H+1)(4n+4),\qquad V=16(W+N+10),\qquad k=NV+1 .
\]
The first $n$ is for the signed case. With $X=dp\lceil\log_2(2d/\varepsilon)\rceil/\tau$ and $\tau=\min(1,p-1)$, the finite branch uses $H\le X^{18\cdot401/\tau}$. The displayed powers are conservative proof budgets.

[`Image.Executes`](../../Legacy/TMJob.lean) uses the executable function `drive W k (2*n)`, starting from four binary lists. It proves the following facts together.

1. The initial heap uses at most two $2W+3$ bit records. The stack starts empty. The instruction tape uses at most $2n(5+3k+k^2)$ bits. The reply tape uses at most $2n(4k)$ bits. The output address table uses $dk$ bits.
2. Execution succeeds with code, stack and replies exhausted. The resulting heap has at most $k$ bits. Reading the directory at the ordinal of each $j\in J$ and then following its address returns a rational whose real value is exactly $x_j$.
3. The interpreter reports $v$ visits, exactly the work of its issued instructions, with $v\le2n$. Each opcode costs one visit and a power of exponent $a$ costs $a+1$. Its transfer counter $C$ satisfies $C\le v\,64(k+1)^3$. The proved combined fee is
\[
 C+v\left[1024(V+1)^4+(k+2)^{c+1}\right]+d(dk+2k+2W+3)
 \ \le\ (H^{104}+s+2)^{(r+3)^{32}(40+9c)} .
\]
The last term budgets one directory and heap scan per returned coordinate. This uses the same $2n$ upper bound and polynomial as the earlier tariff. Equality with the separate visitor's exact count is unnecessary and is not asserted.

The interpreter computes $C$ by charging the three data tape lengths before and after a step, the consumed instruction bits, and each requested heap prefix through the end of its word. These are explicit **data movement charges**. The rational arithmetic and service terms are allowances. The formula does not count all elementary instructions of the Lean runtime or a particular compiled processor.

## What runs

The [dispatcher](../../Machine/TMDispatch.lean) uses a closed instruction set consisting of addressed load, unsigned literal, eleven rational binary operations, flag check, natural floor or ceiling, repeated multiplication, append and receive. A computed exponent must agree with the exponent in the instruction. A flag must agree with the expected Boolean. A successful push satisfies the rational width bound. Subexpressions, partial sums and partial powers use the existing `scalar`, `partSum` and `partPower` proofs. Instruction records contain integers, tags and lists of integer offsets. The interpreter has no access to the real map, proof terms or the mathematical trajectory.

A word has a sign bit and two little-endian $W+1$ bit fields. An instruction has five opcode bits, three $k$ bit fields and zero or more $k$ bit offsets. Each reply packet records its tag and the lengths of the request and reply, followed by both bit strings. The receiver compares the actual request assembled from the current heap against that packet and checks the reply length. The packets are certified by their construction in the theorem. An arbitrary packet with matching shape could contain a false answer. The interpreter is not a verifier for untrusted numerical services.

| Stage | Lean definitions and checks |
| --- | --- |
| Word and instruction encoding | [TMWords](../../Machine/TMWords.lean) `fetch_field`, `parse_pack` and `Ref.valid`. [TMCodec](../../Machine/TMCodec.lean) `decodeOp_encode`, `unpack_packet` and `unpackList_spec`. These prove round trips on the emitted formats. |
| Scalars and control | [TMScalar](../../Legacy/TMScalar.lean) `lower` constructs an instruction list with the correct stack effect for every continuation stack and reply stream. [TMTrace](../../Legacy/TMTrace.lean) `Trace.join` composes runs with exact reply prefixes. [TMController](../../Legacy/TMController.lean) `table` and `compile` cover all constructors of `Batch` and `Code`. |
| Traversals and arrays | [TMIndices](../../Legacy/TMIndices.lean) `ordinals`, `rectangular` and `rows_count` identify numeric ranges and row-major products. `vector_slot` identifies the exact offset $j(2W+3)$ for ordinal $j$ in a serialized vector. [TMFrames](../../Legacy/TMFrames.lean) builds matrix and vector requests from the typed references. |
| Physical reads | [TMScan](../../Legacy/TMScan.lean) `advance` moves one source bit and one mask bit and optionally copies to the destination. [TMRouting](../../Legacy/TMRouting.lean) `routed_step` shows that for every load and every request argument the addressed word can be retrieved this way. The total mask length is `readCost`. These scans start at the left marker with a prepared mask. |
| Binary simulation | [TMProgress](../../Machine/TMProgress.lean) `progress` proves width, address and packet invariants. [TMBinary](../../Machine/TMBinary.lean) `tick` decodes one instruction and materializes the new tapes. [TMSimulation](../../Machine/TMSimulation.lean) `simulate` proves the transition and counter bounds by induction from a successful typed replay. [TMBounds](../../Legacy/TMBounds.lean) `launch` applies this to every constructed trace. [TMJob](../../Legacy/TMJob.lean) `Image.select` and `Image.checked` retrieve the result and prove the fee inequality. |

### External data and callbacks

* **Map.** [TMServices](../../Legacy/TMServices.lean) uses the transmitted coordinates from the source. Tag 0 is a finite-branch point. Tag 1 is a signed batch in row-major order. The reply is the specified dyadic device value. Exact nearest rounding with half ties down is an oracle contract, including at a tie.
* **Signed LP.** Tag 2 submits the signed balance matrix followed by the objective. The answer contains the actual basic optimizer. Its width follows from `cramer_size` and feasibility and optimality come from `BasicLP`. The polynomial-time implementation uses a deterministic rational LP solver with a basic tie rule. The Lean endpoint permits every basic optimizer satisfying the mathematical interface and gives no running-time guarantee on an arbitrary implementation of that interface.
* **Finite games.** [TMGames](../../Legacy/TMGames.lean) `gamePort` composes twice, once for each EAH level. The request contains the tolerance, lower faces and upper faces. Tags 3 and 5 replay a distribution slot at the coarse and fine levels respectively. Tags 4 and 6 replay a terminal response. A packet returns a center plus the corresponding mass, with a zero placeholder for a terminal. The controller executes the actual `body` at that center, including the inner game when applicable. It reconstructs the row and saved data locally. No externally computed controller memory is supplied.
* **What is omitted.** The game packet stream represents retained records, including padded slots. It can replay a repeated row and omits intermediate unsuccessful probes. It need not be the chronological oracle transcript used to discover those records. The logical call bounds in `signedReplay` and `finiteReplay` are for the mathematical algorithms. [`responseTime`](../../Machine/BitMachine.lean) separately budgets the callback visits for any admissible sequence. A witness of `Origin` certifies a legal center with the stated response. It does not identify an actual earlier invocation in a chronological log. The `Distribution` premise gives origin and width, not a running-time proof for the engine.

The [backend argument](BIT-PROOF.md#a-rational-realization-of-the-service-on-paper) gives a polynomial-bit rational EAH construction with bounded centers independent of earlier row lengths and a compact basic law. The [service discussion](BIT-PROOF.md#binary-model-and-the-two-bounds) explains the ordinary rational LP reduction and the distinction between a nearest-value and a weak map oracle. Those are mathematical implementation arguments. Lean does not import a theorem supplying a polynomial-time machine for these services.

## Remaining uniformity obligation

A sufficient missing lemma for each of `Tariff.Signed.Tape.compute` and `Tariff.Finite.Machine.compute` is the following.

> For the fixed controller and fixed backend algorithms, construct one finite program which, on the binary input and any legal prefix of oracle interactions, computes the next scalar instruction, next request or final directory, using only that prefix and its current work tapes. Prove a simulation invariant relating these tapes to the typed controller state up to a consistent relabeling of finite indices. Bound the total time spent generating indices, selecting control paths, assembling masks and moving heads by a polynomial in the stated parameters. For EAH, run the callbacks online, store each reply once, and prove that using the reported incidences into this cache has the same effect as replaying the retained rows.

This concerns the two particular sources. A generic result about `Code` with arbitrary continuations would be false. For example a Lean family can select between two one-step literals using an arbitrary predicate of the problem size before assembling its first instruction. A bound on the emitted lists alone cannot make that predicate computable.

The invariant must handle the actual choices in [BitOuter](../../Machine/BitOuter.lean) and [BitController](../../Machine/BitController.lean). In particular `Build.order` uses `Fintype.equivFin`, the sum compiler takes a finite set's list, `Zip` transports labels, and `gamePort` selects a center from `Origin`. Lean proves correct use of the resulting offsets. It does not construct all of these choices uniformly from input bits. A physical implementation would enumerate coordinates in input order, sort distinct rational breakpoints by exact comparisons, use the explicit rectangular loops for matrices, and index the game cache by the engine's callback numbers.

Two proof parameters also need care. The finite capacity uses an analytic envelope containing a natural logarithm. A computable dominating integer is
\[
 \bar H=\bigl(d\lceil p\rceil\Lambda\lceil1/\tau\rceil\bigr)^{\lceil18\cdot401/\tau\rceil},
 \qquad \Lambda=\lceil\log_2(2d/\varepsilon)\rceil .
\]
Indeed $H\le X^{18\cdot401/\tau}$ and both the base and exponent only increase. The binary logarithm ceiling can use integer doubling. The game slot ceiling in `cutBudget` uses a natural logarithm as well. A concrete program should use the compact support returned by the engine and implicit zero padding, as in the backend argument. A future proof must relate those encodings to the current replay. No equality test against a transcendental expression is assumed here.

Finally, to obtain an elementary transition count, refine the executable `ℕ` and `ℚ` operations, decoding, head restoration and unary control generation to finite-alphabet tape routines. The project proves the addressed scan transitions, serialization lengths, operand bounds, and the Euclidean division count. A local simulation of the remaining arithmetic within polynomial overhead is still required. The source and interpreter results do not by themselves prove this machine theorem.

## Reproduction

From the ignored `lean/` directory with Lean 4.24.0 and Mathlib `f897ebcf72cd16f89ab4577d0c826cd14afaafc7`, run

~~~sh
sh check.sh
sh examples.sh
shasum -a 256 -c validation/sources.sha256
shasum -a 256 -c validation/archives.sha256
~~~

[The tests](examples.sh) specialize both theorems symbolically to reflection on the interval. A separate executable program multiplies $3/2$ by two, checks the result, exchanges a message, takes the ceiling of $5/4$ and cubes it. The output is 8 at bit offset 57, in 14 instructions and 17 visits. The tests cover all eleven binary operations, signs, both rounding directions and power modes. Negative cases include incorrect packet data, tag or length, a failed flag, mismatched exponent, stack underflow, insufficient fuel, a truncated word or header and a width violation. This small program tests the interpreter, independently of the symbolic controller tests.

The prior [bit-cost checkpoint](bits-c56ae35.tar.gz) has SHA-256 `7601d341c3c1498fe8b83f906d83f1cebf0e43f098228446024d4366a8b2b94a`. The audit checks that all 277 prior proof modules still match it byte for byte, along with the original manuscript and review pins.
