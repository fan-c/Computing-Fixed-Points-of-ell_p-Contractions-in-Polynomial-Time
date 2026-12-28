# Rational algorithms on binary tapes

Review target for manuscript `c56ae35` and the [signed](algorithm-review-rational-20261226/ell1-rational.pdf) and [finite](algorithm-review-rational-20261226/ellp-rational.pdf) rational notes. The [earlier correspondence](IMPLEMENTATION.md#rational-review) still applies except for the changes below.

## Short version

**Theorem at the oracle interface.** Let $F$ be a nonexpansive self-map of $[0,1]^d$, $d\ge1$, with rational tolerance $0<\varepsilon\le1$. For $p=1$ and each fixed rational $p>1$, the two modified algorithms return rational $x$ with $\|F(x)-x\|_p\le\varepsilon$ in polynomial binary cost in $d$, the rational input length and $\lceil\log_2(2d/\varepsilon)\rceil$, given the [oracle contracts](BIT-PROOF.md#binary-model-and-the-two-bounds). Here $F$ denotes $F_0$ in the finite note. See [Scope](#scope) for the limit of the Lean claim.

Only two updates change relative to the saved rational source. Both can change later plays.

1. **Signed note, p. 2, line 102 of the TeX.** Keep $U_j$ exactly, $Z_j=\int U_j$, $D_j(x)=\int_0^x U_j/Z_j$. Set $s_j=\lceil 2 Z_j\rceil/2$. Use
   \[
     \psi_j(x)=\frac{s_j x+ Z_j D_j(x)}{s_j+Z_j}.
   \]
   Use its exact inverse and the same transformed query, tangent LP on the previous cloud, cutoff and success test. After failure double $U_j$ on the exact closed interval from the support. The rank coefficient alone was rounded.
2. **Finite note, pp. 4 and 6, lines 191–194 and 259–275.** Compute the same three-term reward $r_j$ from the conditional law, including the exact positive denominator $\nu$. Before the update put
   \[
     \widehat r_j(v)=\frac{\lceil 64d\,r_j(v)\rceil}{64d},\qquad
     U'_j(v)=U_j(v)(1+\widehat r_j(v)/2).
   \]
   Use exact normalization for integration. The reward grid is rational and need not be dyadic. There is no new breakpoint. All three reward terms, Bang flips, both games, the simplex and the local polynomial use the same scalar programs as before this update.

There is **no rounding of weights, interval ends, quantiles, cells, LP coefficients or LP solutions**. No lower cutoff is applied to a positive mass beyond the signed note's own truncation. The signed update is exact continuous base-two doubling. The other branch keeps its continuous multiplicative rule. In each branch use the existing bounded-precision option for the map. The default choice is to send the exact rational point and round the reply only. The theorem also allows a rounded query copy.

## Why these changes suffice

In the signed branch the new inverse divides on each piece by $2s_j+2\cdot2^k$, an integer of bounded length. The old knot denominator occurs once per round. The total true mass charged on failure increases from a bound of $1/4$ to $5/16$ and $\log 2-5/16>1/3$. In the finite branch the exact unrounded expectation bound improves from $3/4$ to $35/48$ with the same parameters. Rounding costs at most $1/64$ in total, keeping the bound below $3/4$. After $t$ rounds all unnormalized heights share denominator $(128d)^t$. These arguments suffice for the original stopping times. They do not establish that exact unrounded variants must have long denominators.

## Scope

The Lean statements are [EndOne.signedTime and EndFinite.finiteTime](../../Machine/BitResults.lean) under `FixedPoint.Bits`. They construct the source programs from the inputs and services, and prove the true residual, call and precision limits, `Job.certified` and `runsWithin`.

* **Checked.** Source-level arithmetic and table programs, exact output references, canonical rational word lengths, bounds for intermediate arithmetic, repeated-state denominators, the basic-law size theorem, finite stored tape and address lengths, visit counts and a polynomial upper bound for the binary schedule. `Job.tapeTime` sums local scan, division and service charges for any events at that schedule's visits. The size theorem for the signed optimum is independent of the chosen basic LP solver.
* **External.** Use a fixed deterministic polynomial-time rational basic LP algorithm. For $p>1$ use the bounded rational EAH service from the appendix. Its size and provenance law is the explicit premise `Distribution`. Its running time and actual callback limit are service requirements. The supplied expectation by itself gives neither. The map is an oracle. The old real-ellipsoid witness has no claimed bit bound.
* **Implementation boundary.** This is a proved binary **cost model** for the two indexed source programs. The appendix gives the mathematical implementation and local simulation argument. Lean does not construct a multitape Turing machine with a proved transition relation. In particular `runsWithin` quantifies over events indexed by the computed visit count. It does not itself show that a machine's execution compiles to those events. Generation of the finite index traversals and addresses, primitive binary tape routines and implementation of the external services have no verified compiler in this project. A specification of one fixed machine with a Lean proof of uniform execution time would still require that simulation theorem. The distinction matters because an arbitrary Lean closure selecting a structural index could conceal computation.

See [the appendix](BIT-PROOF.md) for the oracle precision, bit bounds, proof of the two changes, rational EAH implementation argument, module map and reproduction commands. The original manuscripts and reviewed PDFs are unchanged.
