# Uniform oracle machines for the two rational fixed-point algorithms

Lean proves a **single finite-control four-tape machine for each fixed cutoff exponent**. It starts with the binary input, issues exactly the tagged packets of `Online.run` in order, receives the corresponding service replies, and leaves the same list of rational coordinates on the output tape. Its local transition count is polynomial both in the source input-size parameter and in the actual length of the input word. The residual is bounded by the original $\varepsilon$.

The machine is uniform over dimensions, accuracies, legal service implementations and their initial states. For the finite branch the rational exponent $p>1$ and the backend width level are fixed before choosing a sufficient cutoff. The degree may grow as $p$ approaches one. The formalization proves existence of a transition table by composition. It does not emit a practical solver binary or benchmark the enormous cutoff.

## Public signatures

These declarations are in `FixedPoint.Binary`, with `Online`, `Online.Proof`, `RatGame` and `Selection` open. See [MTResults](../../Machine/MTResults.lean) and the [compiler output](validation/main-results.log).

~~~lean
theorem signedOracle :
    ∃ k₀, ∀ k, k₀ ≤ k → ∃ (M : Machine) (c d : ℕ),
      ∀ (x : Input) [NeZero x.d] (P : One.Input (Fin x.d)),
      x.p = 1 → (x.eps:ℝ) = P.ε →
      ∀ (S : Type) (o : Service S), MapLaw P.F o → BasicLaw o → ∀ b,
      ∃ y, Certified k c d M x o b y ∧ y.length = x.d ∧ InCube (Check.vector x.d y) ∧
        One.dist₁ (P.F (Check.vector x.d y)) (Check.vector x.d y) ≤ P.ε

theorem finiteOracle (v : ℚ) (level : ℕ) :
    ∃ k₀, ∀ k, k₀ ≤ k → ∃ (M : Machine) (c d : ℕ),
      ∀ (x : Input) [NeZero x.d] (P : Problem (Fin x.d)),
      x.p = v → (x.p:ℝ) = P.p → (x.eps:ℝ) = P.ε →
      let X := rounded P x.snap
      let ord := orders X
      ∀ (S : Type) (o : Service S), MapLaw P.F₀ o →
      Games.Backend (configured k x o) P level ord → ∀ b,
      ∃ y, Certified k c d M x o b y ∧ y.length = x.d ∧ InCube (Check.vector x.d y) ∧
        dp P.p (P.F₀ (Check.vector x.d y)) (Check.vector x.d y) ≤ P.ε
~~~

The input encodes $d>0$, rational $p,\varepsilon$ and the transmitted-copy flag. The mathematical instances `One.Input` and `Problem` supply a nonexpansive cube map and the admissible parameters. They occur only in the specification and proof. The table receives no mathematical witness, future answer, schedule or transcript.

In [MTLowering](../../Machine/MTLowering.lean), write $s=$ `Online.inputSize x`, $K=s^{k+1}$ and $z=$ `Online.run x k o b`. The letter `d` in `Certified k c d` is a time exponent. The dimension is `x.d`.

* `Certified` implies `z.2 = .answer y`, `Charge.Measured x k z.1 y` and at most $A=$ `(totalCost k).eval s` exchanges.
* Some exact count $n$ satisfies `OnlineRun M o b x y z.1.past n`. The observable log is `chronology z.1.past`, the reverse of the newest-first history with each request and reply encoded. Its order and repeated slots matter.
* For every choice of historical counters $i,j,l$, put $r=$ `Charge.size K z.1 y i j l`. Then $n\le r(1+r)^c$. In particular this holds for the measured counters. Independently $n\le$ `(Charge.time k c).eval s` and $n\le (|\mathrm{code}(x)|+2)^d$. The elementary transition proof precedes the comparison to `Charge.bill`.
* [Certified.payload and withServices](../../Machine/MTServices.lean) also charge the bit lengths of all actual packets in both directions, a unit per port action and the final output length. With one additional internal service cost per exchange bounded by $(|\mathrm{code}(x)|+2)^j$ for a fixed $j$, their sum with local transitions has a polynomial bound. This last premise applies only to that additional summand.

## What executes

[Tape](../../Machine/MTTape.lean) represents a two-way tape relative to its head. Each cell holds a zero, a one or a blank. A [Machine](../../Machine/MTGraph.lean) has finitely many control states and a fixed table on the current state and the four scanned symbols. Each ordinary transition writes one cell and moves at most one place on each tape. The other action invokes a service on tape B. The machine starts on A with three blank scratch tapes and stops with only A occupied.

[Operates](../../Machine/MTOnline.lean) is the exact online semantics. A port step requires B to contain precisely the encoding of one request $q$. The replacement word is the encoding of `(o b q).1` and the next service state is `(o b q).2`. Only B is replaced. The table has no access to the service state. This oracle action contributes one exchange and zero local transitions. Preparing B, reading the reply and restoring the continuation are ordinary charged head movements. [code_injective](../../Machine/MTParse.lean) and `show_injective` give unambiguous packets, and `Operates.deterministic` proves uniqueness of final tapes, log and exact local count for a given start and service.

The [prefix code](../../Machine/MTTree.lean) writes a leaf as `0` and an ordered pair as `1` followed by both encodings. A list is a chain of head-tail pairs ending in a leaf. A Boolean is a leaf or a fork of two leaves. Naturals use least-significant-bit-first digit lists with an empty list for zero. An integer $a$ uses the two binary natural magnitudes $\max(a,0),\max(-a,0)$. A rational uses its reduced integer numerator and positive natural denominator. The dimension field uses $d$ copies of false, which accounts for the dimension term in $s$. [input_mass](../../Machine/MTInput.lean) proves $|\mathrm{code}(x)|\le8s$. `Has.inputLow` supplies the reverse polynomial comparison.

The [port identifiers](../../Machine/MTSelect.lean) in order from 0 through 5 are map, signed LP, coarse opening, fine opening, coarse row, fine row. A request is its identifier paired with its rational payload. A reply is a rational list. Center and distribution replies retain the source protocol's own leading tag.

## From the source to individual head transitions

| Operation | Lean proof | Key invariant |
| --- | --- | --- |
| Finite commands | [Exec.lower](../../Machine/MTLower.lean), [compile](../../Machine/MTCompile.lean) | Two physical transitions per single-symbol edit, one per branch or loop test. Composition preserves chronology. |
| Read, copy and reorder | [scanAll](../../Machine/MTScan.lean), [copyTop and swapTop](../../Machine/MTTransfer.lean) | D counts outstanding tree slots. A completed scan leaves the suffix untouched. |
| Composition and loops | [Computes](../../Machine/MTCompute.lean), [Iteration.run](../../Machine/MTLoop.lean), [iterate](../../Machine/MTIterate.lean) | One command works for every index and every suffix. Only the encoded state is on the tape. Decreasing rank bounds iterations. Nonincreasing space bounds each probe and update. |
| Signed carry and borrow | [carry_law](../../Machine/MTCarry.lean), [Has.ripple](../../Machine/MTAdd.lean) | Each column emits one low bit. A final borrow discards the lower digits for truncated natural subtraction. |
| Products and quotients | [Has.mul](../../Machine/MTMultiply.lean), [long_ok](../../Machine/MTLong.lean), [Has.divide](../../Machine/MTDivide.lean) | Shift and add preserve the product plus accumulator. Long division reads high bits first and keeps the remainder strictly below the positive divisor. Zero divisors have a separate branch. |
| Reduced rational operations | [Has.gcd](../../Machine/MTGcd.lean), [Has.zDiv](../../Machine/MTInteger.lean), [Has.make](../../Machine/MTRational.lean), [Has.alu](../../Machine/MTALU.lean) | Euclidean rank decreases by the half-remainder bound. Normalization, division by zero, comparisons and natural floors and ceilings agree with the source. |
| Addressing | [Has.index](../../Machine/MTIndex.lean), [Has.fetch](../../Machine/MTHeap.lean), [Has.val and Has.data](../../Machine/MTEval.lean) | Newest matching key wins. Missing indices return zero. Traversals stop at the end of stored data. Wire output is built in increasing index order. |
| Frames and branches | [chart_closed](../../Machine/MTLabels.lean), [Has.select](../../Machine/MTSelect.lean), [Has.exec](../../Machine/MTActions.lean), [Has.again](../../Machine/MTDispatch.lean) | Each source subcommand and loop return has a finite label. Frames contain a label and two counters. A false loop test discards its candidate counter write. |
| Boot and storage | [boot_code and dispatch_code](../../Machine/MTBoot.lean), [index_room](../../Machine/MTAddresses.lean), [Room.next and Room.ask](../../Machine/MTRoom.lean), [Room.bits](../../Machine/MTStorage.lean) | $K$ is computed from the input. The live state includes the input, suspended frames, heap and current reply. Every stored name, all three subscripts, every rational and both counters have bounded encodings. |
| Port and finish | [react_ask](../../Machine/MTPacket.lean), [Device.call](../../Machine/MTDevice.lean), [Device.diagnostic](../../Machine/MTJourney.lean) | Tape B carries the complete request. The reply prefixes the saved continuation. The terminal header contains the exact source rejection bit on reachable finishes. |
| Full run | [Device.journey](../../Machine/MTJourney.lean), [Device.execute](../../Machine/MTProgram.lean), [Path.online](../../Machine/MTOnline.lean), [lowering](../../Machine/MTLowering.lean) | Induction on remaining `due` covers both internal and oracle steps. Each reply is generated by the service at the current request. |

**Final diagnostic.** The source repeats a receipt test against prior map queries at exit. Its correctness is already proved by [SimReturn](../../Machine/SimReturn.lean), [SimAudit](../../Machine/SimAudit.lean) and the source simulations [NumSigned](../../Machine/NumSigned.lean) and [FnComplete](../../Machine/FnComplete.lean). At each reachable result, `last_turn` derives `audit x u.past y = true` from that invariant. `Device.diagnostic` proves the actual terminal tape has `!audit x u.past y` followed by the output. Thus the machine can use the constant false header on this branch, test it, and pop it. This is a proved elimination of the repeated test. It avoids keeping a history tape. Numerical rejection guards are likewise specialized on states where the invariant proves they pass. The observable equivalence is for legal services. The proof does not implement an independent diagnostic on arbitrary corrupt histories.

**Time derivation.** Let $w=(3K+6)A$ and $R=K+w$. Then $R+1\le r$. The stack has at most $A$ frames and the heap has at most $5+A$ records. `buffer R` bounds every live encoding, request and reply, including framing. For fixed exponents $a,b$ supplied by the boot and dispatch programs, put $B=$ `buffer R`. [Device](../../Machine/MTDevice.lean) and [Program](../../Machine/MTProgram.lean) prove the upper bound
$$
(8R+2)^a+R\big((B+2)^b+16B+32\big)+6.
$$
The total number of body iterations is bounded by the starting `due`, at most $A\le R$. Every call decreases this potential even after installing the reply. `bill_cover` absorbs this explicit polynomial into $r(1+r)^c$. `Path.online` then supplies an exact count below that bound.

## Numerical and service boundaries

The [source proof map](SIMULATION.md) gives the correspondence to both rational review notes. The checked [two numerical changes](BIT-COMPLEXITY.md) remain the signed half-step rank and finite reward rounding. Both controllers keep continuous piecewise densities, exact quantiles and exact logical box endpoints. The machine introduces no rounding. It transmits the optional rounded query copy and reads the prescribed map reply.

* [MapLaw](../../Machine/SimMap.lean) requires the specified nearest-dyadic evaluation with downward half ties on valid requests. The only map call sites are [the signed query](../../Machine/SimSite.lean) and [the finite trial](../../Machine/SimTrial.lean). Both apply `map_step` with the numerical precision $n\le W=K$, even though the packet writes this integer in binary. The reply has exactly $d$ coordinates. This is a precision oracle. Exact tie decisions for an arbitrary representation of a real map are outside the theorem.
* [BasicLaw](../../Machine/SimBasic.lean) requires an exact basic optimal probability law for each feasible signed LP. Feasibility and the size of any basic reply are proved on the client side. For $m$ columns the packet has $2+m(d+1)$ entries and the reply has $m$. The [standalone LP reduction](../../RationalLP.lean) and [signed packet adapter](../../Machine/RSLP.lean) now implement this contract from ordinary rational optima. The polynomial-time LP theorem remains external.
* [Games.Backend](../../Machine/SimFinite.lean) requires the [nested session protocol](../../Machine/SimOuter.lean) with [short in-box centers, legal affine rows and chronological law replies](../../Machine/SimService.lean). In dimension $a$ the opening has $2+2a$ entries, each row and center $1+a$. For half allowance $\eta$, at most $\lceil 2a(a+1)\log(12a^{3/2}/\eta)\rceil+1$ rows are permitted. The tagged law has one weight per submitted slot, has support at most $a+2$ and guarantees expected payoff at most $2\eta$ everywhere on the box. A duplicate row is a new slot. [The session adapter](../../Machine/RSAdapter.lean) now constructs this contract from [standalone EAH](../../RationalEAH.lean). The [new composition theorems](../../Machine/RSResults.lean) require only the rounded map and ordinary rational LP. See the [cost and conformance proof](RATIONAL-SERVICE.md) for the distinction between the verified transitions of the controller and the separate bit implementation of service operations.

## Reproduction

Use Lean 4.24.0 with Mathlib `f897ebcf72cd16f89ab4577d0c826cd14afaafc7`. From `lean/` run `sh check.sh`, `sh examples.sh`, `sh examples-density.sh` and `sh examples-binary.sh`. The last test executes the compiled transition tables of the packet handler for a continuation, an exit and a one-coordinate map transaction. It checks the request tape, installs a reply, checks the restored tapes and verifies the counts. See [the output](validation/binary-example.log). This regression covers those packet branches. The general controller guarantee is the induction above.

The [strict build](validation/build.log), [fresh project build](validation/clean-build.log), [transitive axiom checks](validation/axioms.log), [audit](validation/audit.log) and [archive pins](validation/archives.sha256) are local. The check of the historical source bodies requires keeping the earlier archives next to the project. The [binary source snapshot](binary-machine-c56ae35.tar.gz) excludes nested archives and generated build products.
