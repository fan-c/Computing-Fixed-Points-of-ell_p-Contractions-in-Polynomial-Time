# Computing Fixed Points of ℓ<sub>p</sub>-Contractions in Polynomial Time

Fan Chen and Constantinos Daskalakis (MIT)

We have been developing and polishing these results since **December 7, 2026**. In view of the concurrent work of Kim and Fan, *Polynomial-Time Fixed-Point Computation in Every Fixed ℓ<sub>p</sub> Norm* (arXiv:2612.20066), we are sharing our current write-ups now. They reflect our own understanding of the algorithms and of their connections to existing approaches.

This repository is the git history of our Overleaf project, exported through Overleaf's git integration and pushed to GitHub unchanged. The final commit prepares the release: it removes working drafts and source comments and renames the write-ups.

## Contents

- **`ell_1.pdf` (source `ell_1.tex`): the case p = 1.** Our polynomial-time algorithm for ℓ<sub>1</sub>-contractions.
- **`ell_p.pdf` (source `ell_p.tex`): the case 1 < p < ∞.** A deterministic polynomial-time algorithm for every fixed 1 < p < ∞.

Both algorithms locate the fixed point by running multiplicative weights over its coordinates. For p > 2, the running time of the algorithm in the concurrent work has degree linear in p, whereas the running time here is independent of p.

## Status

The result for general p is still being rewritten. The presentation may change, and we will post updated versions here.

## AI usage

GPT Astra 6.2 developed quasi-polynomial-time algorithms for both cases in interactions with the authors. We then guided it to simplify the approaches and ultimately to identify polynomial-time algorithms. We independently verified the proofs, extracted the key ideas, simplified the algorithms and their analysis, and prepared the current drafts with Claude Opus and GPT Astra.
