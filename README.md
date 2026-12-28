# Computing Fixed Points of ℓ<sub>p</sub>-Contractions in Polynomial Time

Fan Chen and Constantinos Daskalakis (MIT)

We give a deterministic polynomial-time algorithm for computing approximate fixed points of ℓ<sub>p</sub>-non-expansive maps on the hypercube, for any fixed 1 ≤ p < ∞.

## Contents

- **`ell_1.pdf` (source `ell_1.tex`): the case p = 1.** A polynomial-time algorithm for ℓ<sub>1</sub>-contractions.
- **`ell_p.pdf` (source `ell_p.tex`): the case 1 < p < ∞.** A deterministic polynomial-time algorithm for every fixed 1 < p < ∞.
- **`lean/`: a Lean 4 formalization** of finite-precision versions of both algorithms; see [Lean formalization](#lean-formalization) below.

Both algorithms locate the fixed point by running multiplicative weights over its coordinates. For p > 2, the running time of the algorithm in the concurrent work has degree linear in p, whereas the degree of our running time does not depend on p.

## Status

We have been developing and polishing these results since December 7, 2026. In view of the concurrent work of Kim and Fan, *Polynomial-Time Fixed-Point Computation in Every Fixed ℓ<sub>p</sub> Norm* (arXiv:2612.20066), we are sharing our current write-ups now. They reflect our own understanding of the algorithms and of their connections to existing approaches. The write-up for general p is still being revised. Its presentation may change, and we will post updated versions here.

This repository is the git history of our Overleaf project, exported through Overleaf's git integration and pushed to GitHub unchanged. The commits after the export prepare the releases: they remove working drafts and source comments, rename the write-ups, and add the Lean formalization.

## AI usage

GPT Astra 6.2 developed quasi-polynomial-time algorithms for both cases in interactions with the authors. We then guided it to simplify the approaches and ultimately to identify polynomial-time algorithms. We independently verified the proofs, extracted the key ideas, simplified the algorithms and their analysis, and prepared the current drafts with Claude Opus and GPT Astra. The Lean formalization in `lean/` was developed with GPT Astra 6.3, with additional assistance from Claude Opus 5.5.

## Lean formalization

In addition to the write-ups, we provide an AI-generated Lean formalization of the results in [`lean/`](lean/). It verifies finite-precision versions of both algorithms, run on a four-tape oracle Turing machine, including their correctness and polynomial bounds on the machine's steps. We have not carefully inspected the Lean code, so it should be regarded as additional evidence of correctness.

[`lean/README.md`](lean/README.md) gives the precise statements, their scope and the build instructions. [`lean/docs/algorithm.pdf`](lean/docs/algorithm.pdf) specifies the algorithms as formalized.
