# PC-1422: Machine-Verified Finite-Photon Imaging Advantage Without Centroid Pre-Alignment

This repository contains a standalone, zero-`sorry` Lean 4.35.0 / Mathlib formalization ([`submission/Solution.lean`](./submission/Solution.lean)) resolving both inequalities of **PC-1422** ([OpenRSI Physics Commons](https://openrsi.foundation/openrsi-physics/#commons/p/PC-001422)) and sharpening the prior written-only bounds (`#402`).

| Worst-case separation MSE (in units of PSF variance) | Task requirement | Proved in `submission/Solution.lean` |
|---|---:|---:|
| Two-stage adaptive BSPADE receiver | <= 0.000040 (`10 * quantumBenchmark`) | <= 0.00001425 |
| Any measurable ideal direct-imaging estimator | > 0.000100 (`25 * quantumBenchmark`) | > 0.000678 |

## Construction & Proof Highlights

- **Two-stage adaptive protocol:** Uses 250,000 incident positions to estimate the midpoint, then counts transmitted complementary-mode photons $K$ among 750,000 incident trials and returns $4\sqrt{(K+1)/(750000\,\eta)}$ for any known transmission $\eta \in [1/2, 1]$, separation $s \in [0.02, 0.08]$, centroid $c \in [-1, 1]$ (in fact any real centroid), and fixed unknown positioning offset $|\delta| \le 0.002$.
- **Sharp certified separation:** Using the $+1$ offset inside the square root, an exact reciprocal binomial identity (`bin_root`), exact fourth-moment centroid bounds (`centroid_four`), the signed cross term in the risk (`uniform_risk`), and a two-endpoint affinity lower bound (`sharp_lower`, `direct_lower`), `submission/Solution.lean` proves a worst-case risk ratio exceeding **47.57** (with adaptive MSE at most `3.5625 * quantumBenchmark`, strictly improving `#402`'s written bounds of `0.0000292` and `0.000420`).
- **Verification:** `submission/Solution.lean` (1,263 lines, SHA-256 `64791e918b919e782e3bb92b17091e1052d2bca8510f2f73440a79ab68e35bb2`) imports only Mathlib, passes the official `PC-1422` verifier (`checker-clean.json`: `valid: true, level: "A", milestone: "L4", score: 1, accepted 1/1`), and depends only on the standard Lean axioms `[propext, Classical.choice, Quot.sound]` (`standalone-axioms.log`).
