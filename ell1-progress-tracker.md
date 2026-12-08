# Tracker: public progress on approximate fixed points of ℓ1-contractions

**Last checked:** 2026-12-08

## Bottom line

As of 2026-12-08, there is **no public polynomial-time or quasi-polynomial-time algorithm for general ℓ1-contractions** on [0,1]^d (arXiv and the web).

- The best general time bound for ℓ1 is still exponential in d. Chen–Li–Yannakakis (Feb 2026) get O(log^⌈d/2⌉(1/ε)) for constant d.
- The best query bound for ℓ1 is O(d²(log 1/ε + log 1/(1−λ))) (HLSW). That algorithm is query-efficient only, not time-efficient.
- Every 2026 time breakthrough is for **ℓ∞** (subexponential, then quasi-poly, then poly via OpenAI) or **even p** (poly, DFZ). DFZ name p = 1 as a barrier for their method.
- ARRIVAL, the main application of ℓ1, now has a claimed poly-time algorithm (Fan–Kim, Nov 26). It works on the routing functions directly and **does not** solve general ℓ1-contraction.

**Not verified:** I could not read OpenAI's LP preprint (Section 6, the "hidden vector problem") or the full text of Fearnley's exposition. Both are described only in terms of ℓ∞. Before submitting, check by hand that the abstract problem does not already cover ℓ1 or polyhedral norms. That is the main scooping risk.

## Status by norm

| Norm | Best known (time) | Source |
|---|---|---|
| ℓ2 | poly | classical (ellipsoid / inscribed ellipsoid: STW93, HKS99) |
| even p ≥ 2 | poly(d, p, log 1/ε), independent of γ | Daskalakis–Farina–Zhang, arXiv:2607.23863 (Jul 26; v2 Nov 13), SODA 2027 |
| ℓ∞ | **poly** (claimed) | OpenAI "Strongly polynomial linear programming" (GitHub openai/math, Nov 24); exposition: Fearnley, arXiv:2612.02217 (Dec 1) |
| ℓ∞ | quasi-poly: log(1/ε)^O(log² d) | Soleymani–Farina, arXiv:2610.30122 (Oct 22) |
| ℓ∞ | subexp: (log 1/ε)^O(√d log d) | Feodorov–Haslebacher, arXiv:2604.01006 (Apr 1), FOCS 2026 |
| **ℓ1** | O(log^⌈d/2⌉(1/ε)) for constant d; otherwise exp(d) | Chen–Li–Yannakakis, arXiv:2602.10296 (Feb 10) |
| **ℓ1** | query complexity O(d²(log 1/ε + log 1/(1−λ))), not time-efficient | Haslebacher–Lill–Schnider–Weber, FOCS 2025; journal version ThCS, Oct 27, 2026 |
| ARRIVAL (reduces to ℓ1) | poly (claimed; bypasses general ℓ1) | Fan–Kim, arXiv:2611.33785 (Nov 26) |
| ARRIVAL | 2^O(n^{1/3} log^{2/3} n) | Ghorbani–Lopes–Mnich, arXiv:2610.28241 (Oct 20); uses ℓ1-centerpoints |

## 2026 timeline (contraction fixed points)

- 2026-02-10: Chen, Li, Yannakakis, *Quadratic Speedup for Computing Contraction Fixed Points* (arXiv:2602.10296). ℓ∞ **and ℓ1**: O(log^⌈k/2⌉(1/ε)) for constant k, improving FGMS20 for ℓ1.
- 2026-04-01: Feodorov, Haslebacher, *Faster Approximate Fixed Points of ℓ∞-Contractions* (arXiv:2604.01006, FOCS 2026). First subexponential ℓ∞ algorithm. A footnote points to CLY26 for a related ℓ1 result.
- 2026-07-26: Daskalakis, Farina, Zhang, *Polynomial-time computation of ℓp-contraction fixed points for even p* (arXiv:2607.23863). Open questions include p ≠ even, and whether non-even p reduce to ℓ4. They flag p = 1 as a barrier: polynomial approximation of |x| needs degree ~1/ε.
- 2026-10-20: Ghorbani, Lopes, Mnich, *ARRIVAL in cube-root subexponential time* (arXiv:2610.28241).
- 2026-10-22: Soleymani, Farina, *A Quasipolynomial Algorithm for ℓ∞ Contractions* (arXiv:2610.30122). ℓ∞ only. Its related work lists the ℓ1 state of the art as FGMS20 and CLY26.
- 2026-10-27: HLSW published in TheoretiCS (vol. 2026, art. 17).
- 2026-11-03: Chen, Li, Yannakakis, *A Decomposition Theorem and a Simple Algorithm for Contraction Fixed Points* (arXiv:2611.01302). ℓ∞ only.
- 2026-11-24: OpenAI math release: strongly polynomial LP. Its Section 6 abstract problem covers ℓ∞-contraction. Not peer reviewed; Lean only checks the rational case.
- 2026-11-26: Fan, Kim, *A Polynomial-Time Algorithm for ARRIVAL* (arXiv:2611.33785).
- 2026-12-01: Fearnley, *How OpenAI Solved the L∞-Norm Contraction Problem in Polynomial Time* (arXiv:2612.02217).

## Possibly missing from main.bib

Relevant to the intro / related work, and not yet cited:

- CLY26 quadratic speedup (arXiv:2602.10296): the current best ℓ1 time bound, so it is the natural baseline to cite.
- Fearnley–Gordon–Mehta–Savani, *Unique End of Potential Line* (JCSS 2020 / arXiv:1811.03841): the earlier O(log^d(1/ε)) bound for ℓ1 and UEOPL membership.
- Soleymani–Farina (arXiv:2610.30122) and Feodorov–Haslebacher (arXiv:2604.01006): the ℓ∞ subexp → quasi-poly line.
- Ghorbani–Lopes–Mnich (arXiv:2610.28241): uses ℓ1-centerpoints for ARRIVAL.
- Update DFZ26: now SODA 2027 (as cited by Soleymani–Farina). HLSW25 now has a TheoretiCS journal version.

## How to re-check

Searches to re-run: "ℓ1 contraction fixed point", "ℓ1-contraction polynomial time", "ℓp contraction odd p", "Manhattan norm nonexpansive fixed point", "ARRIVAL polynomial", "hidden vector problem ℓ1". Also scan arXiv cs.CC / cs.DS / cs.GT listings, and check new versions of 2612.02217, 2610.30122, 2607.23863, and the OpenAI math repo.
