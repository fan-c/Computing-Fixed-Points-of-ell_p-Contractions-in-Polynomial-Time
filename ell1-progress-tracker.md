# Tracker: public progress on approximate fixed points of ℓ1-contractions

**Last checked:** 2026-12-08 (second, more thorough pass)

## Bottom line

As of 2026-12-08, there is **no public polynomial-time or quasi-polynomial-time algorithm for general ℓ1-contractions** on [0,1]^d. That holds for arXiv, the AI-generated math outlets (openai/math, anthropics/formal-math, Hexagon, anonymath), and general web search.

- Best general **time** bound for ℓ1: O(k·log^⌈k/2⌉(1/(εγ))), still exponential in d (Chen–Li–Yannakakis, Feb 2026).
- Best **query** bound for ℓ1: O(d²(log 1/ε + log 1/(1−λ))) (HLSW). It saves queries but not running time.
- All 2026 running-time breakthroughs are for **ℓ∞** (subexp → quasi-poly → poly) or **even p** (poly).
- ARRIVAL, the main ℓ1 application, has a claimed poly-time algorithm (Fan–Kim, Nov 26). It works with the routing functions directly and does not solve general ℓ1-contraction.

## The poly-time ℓ∞ result does not cover ℓ1 (verified)

- **OpenAI, "Strongly polynomial linear programming"** (openai/math, Nov 24 edition). Its contraction section is titled "Contractions in max norm". The only mention of other norms is one footnote: "For other norms see [STW, HKS, HLSW, DFZ]". The paper makes no ℓ1 claim; I grepped all `build/*.tex` source files.
- **Fearnley, arXiv:2612.02217** (Dec 1). Exposition of OpenAI's method for L∞ only. The text never mentions ℓ1, other ℓp, polyhedral norms, or ARRIVAL.
- **NEW: Hajiaghayi–Mittal, hexagon:2612.00833** (posted **Dec 8, 2026**), "Explicit Polynomial Bounds for Linear Programming and Maximum-Norm Fixed Points". Gives explicit exponents for the OpenAI framework: ℓ∞-contraction in O(min{d^29.67 L^27.88, L(d+L)^39.967}) bit work. Labelled a mix of human-written and AI-generated text. Max-norm only, with no ℓ1 or other norms; its open questions (Section 14) are about schedules and exponents.

## Status by norm

| Norm | Best known (time) | Source |
|---|---|---|
| ℓ2 | poly | classical (STW93, HKS99) |
| even p ≥ 2 | poly(d, p, log 1/ε), independent of γ | Daskalakis–Farina–Zhang, arXiv:2607.23863 (v1 late Jul, v2 mid-Nov), SODA 2027 |
| ℓ∞ | poly (claimed); explicit degree ≈ 40 | OpenAI LP preprint (Nov 24); Fearnley 2612.02217 (Dec 1); Hajiaghayi–Mittal hexagon:2612.00833 (Dec 8) |
| ℓ∞ | quasi-poly: log(1/ε)^O(log² d) | Soleymani–Farina, arXiv:2610.30122 (Oct 22) |
| ℓ∞ | subexp: (log 1/ε)^O(√d log d) | Feodorov–Haslebacher, arXiv:2604.01006 (Apr 1), FOCS 2026 |
| **ℓ1** | O(k log^⌈k/2⌉(1/εγ)) for constant k; otherwise exp(d) | Chen–Li–Yannakakis, arXiv:2602.10296 (Feb 10) |
| **ℓ1** | query complexity O(d²(log 1/ε + log 1/(1−λ))), not time-efficient | HLSW, FOCS 2025; TheoretiCS journal version Oct 27, 2026 |
| ARRIVAL (reduces to ℓ1) | poly (claimed; bypasses general ℓ1) | Fan–Kim, arXiv:2611.33785 (Nov 26) |
| ARRIVAL | 2^O(n^{1/3} log^{2/3} n) | Ghorbani–Lopes–Mnich, arXiv:2610.28241 (Oct 20); uses ℓ1-centerpoints |

Related ℓ∞-side items in openai/math, none about ℓ1: deterministic and randomized quasi-poly mean-payoff games (Sep 25); quasi-poly stochastic mean-payoff and mean-payoff parity games (Oct 5).

## DFZ explicitly flag p = 1 as a barrier

DFZ (2607.23863) give no ℓ1 algorithm. They note that polynomial approximation of |x| on [−1, 1] needs degree ~1/ε. Their open questions ask about non-even p, and whether non-even p reduce to ℓ4.

## What was searched (2026-12-08)

- **arXiv / web:** many queries ("ℓ1 contraction", "ℓ1-contraction polynomial/quasipolynomial/subexponential", "Manhattan norm nonexpansive", "ℓp contraction odd p", ARRIVAL, December 2026 postings). No ℓ1 time result beyond CLY26.
- **openai/math** (cloned at commit of Dec 4; 769 preprint folders): grepped CONTENTS.md and folder names for contraction / fixed point / nonexpansive / ℓ1 / ARRIVAL / stochastic games. Only ℓ∞ or game papers.
- **anthropics/formal-math** (commit of Dec 2; 6 projects): nothing related.
- **IPRIT/ai-math-atlas** (index of 745 OpenAI and Anthropic preprints): no contraction fixed-point items beyond the above.
- **Hexagon** (hexagonmath.org): searched contraction (71 hits), fixed point (33), ell_1 (19), l1 (6), ARRIVAL (5), nonexpansive (2), mean-payoff (1), Banach (35), Lipschitz (22). Zero hits for fixpoint, Manhattan, TFNP, UEOPL, stochastic game, switch graph. **Only relevant hit: 2612.00833 (ℓ∞).**
- **anonymath.ai:** searched contraction, fixed point, nonexpansive, Banach, ARRIVAL, ℓ1, Manhattan, TFNP/CLS/PPAD, stochastic/mean-payoff games. Nothing relevant.
- **GitHub repo search:** one query ("contraction fixed point", 14 repos). Nothing relevant. Further queries were rate-limited, so this part is incomplete.
- **Not searched:** MathHelm (a discussion forum for existing AI papers, not a venue for new results).

## Possibly missing from main.bib

- CLY26 quadratic speedup (arXiv:2602.10296): the current best ℓ1 time bound.
- Fearnley–Gordon–Mehta–Savani, *Unique End of Potential Line* (JCSS 2020): the earlier O(log^d(1/ε)) bound for ℓ1.
- Soleymani–Farina (2610.30122) and Feodorov–Haslebacher (2604.01006): the ℓ∞ subexp → quasi-poly line.
- Hajiaghayi–Mittal (hexagon:2612.00833), if you cite explicit ℓ∞ bounds.
- Ghorbani–Lopes–Mnich (2610.28241): uses ℓ1-centerpoints for ARRIVAL.
- Update DFZ26 to SODA 2027; HLSW25 now has a TheoretiCS version.

## How to re-check

1. Hexagon: `https://hexagonmath.org/search?q=<term>&per_page=100` for contraction / fixed point / ell_1 / nonexpansive / ARRIVAL. Sort by newest.
2. anonymath: `https://anonymath.ai/papers?q=<term>`.
3. openai/math: `git clone --depth 1 --filter=blob:none --sparse https://github.com/openai/math`, then grep CONTENTS.md and history.md. Also check anthropics/formal-math.
4. arXiv: cs.CC / cs.DS / cs.GT new listings. Check for new versions of 2602.10296, 2610.30122, 2607.23863, 2611.33785, and 2612.02217.
