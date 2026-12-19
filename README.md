# The Mumford–Tate Conjecture Holds at the Prime 2 for Mixed Motives

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v2` (First version: December 18, 2026 UTC; This version: December 19, 2026 UTC)  
**Preprint:** [Zenodo (`v2`): 10.5281/zenodo.25432749](https://doi.org/10.5281/zenodo.25432749) · [Zenodo (`v1`): 10.5281/zenodo.25394385](https://doi.org/10.5281/zenodo.25394385) · [Zenodo (latest version): 10.5281/zenodo.25394384](https://doi.org/10.5281/zenodo.25394384) · [Hexagon Math: 2612.04102](https://hexagonmath.org/2612.04102) ([`v1`](https://hexagonmath.org/2612.04102v1))  
**Lean 4 formalization (`v2`):** https://github.com/david44hello/paper_mixed-motives-absolute-hodge-2-adic-mumford-tate/tree/v2/lean

[Read the v2 paper](paper/mixed_motives_absolute_hodge_2_adic_mumford_tate_v2.pdf) · [v2 LaTeX source](paper/mixed_motives_absolute_hodge_2_adic_mumford_tate_v2.tex)

## Abstract

Let K be a finitely generated subfield of ℂ and M a mixed Nori motive over K, for instance the relative cohomology of a pair of algebraic varieties over K, possibly open or singular. We prove that rational Hodge classes in the realizations of M are absolute Hodge: their conjugates under every automorphism of ℂ are again Hodge classes, compatibly in algebraic de Rham cohomology and in 2-adic étale cohomology. We prove the Mumford–Tate conjecture for M at the prime 2: the identity component of the Zariski closure of the 2-adic Galois image is the 2-adic scalar extension of the mixed Mumford–Tate group, including its unipotent radical, and the full 2-adic Galois group, with its group of components, is determined by one rational group. As a consequence, for cycles homologous to zero on a smooth projective variety over K, the kernel of Griffiths' complex Abel–Jacobi map on any finite list of cycles equals, integrally, the kernel of the 2-adic Abel–Jacobi map with values in the torsion-free quotient of 2-adic cohomology; in particular a cycle has non-torsion complex Abel–Jacobi image if and only if its 2-adic image is non-torsion, and an extension of motives splits as mixed Hodge structures if and only if it splits 2-adically. At an odd prime ℓ the same statements hold only under two explicit hypotheses on the odd-prime comparison machinery that we use; these are not proved here, and we isolate exactly where they enter. To the extent permitted by Mathlib, the main results are verified in Lean.

## Lean 4 Formalization

To the extent permitted by Mathlib, the main results are verified in Lean 4 in [`lean/`](lean/) with zero custom axioms, checked with `lake comparator` against [`comparator/`](comparator/) using `nanoda 0.4.32`:

- [Lean proofs](lean/) of deductions on realization data for Theorems A and B, Corollaries C and D, connected and full groups, absolute Hodge classes, equality of the integral Abel–Jacobi kernels, splitting, and periods (56 audited declarations in `lean/`). Explicit hypotheses include the cited results, the prime conditions of Table 1 (preserving the odd-prime conditional scope), and the geometric and analytic steps constructing the comparison data and measurement tests. See [`lean/WHAT_TO_READ.md`](lean/WHAT_TO_READ.md) for the exact scope and required inputs.
- [Statement comparison](comparator/) for 23 compared theorems, with the configuration for `lake comparator`.

The initial `v1` release remains preserved at tag [`v1`](https://github.com/david44hello/paper_mixed-motives-absolute-hodge-2-adic-mumford-tate/tree/v1).

## Rights

- **Manuscript and LaTeX source (`paper/`):** Copyright © 2026 Dave Goel. All rights reserved.
- **Lean 4 formalization and comparator harness (`lean/`, `comparator/`):** Licensed under the Apache License, Version 2.0; see [`LICENSE`](LICENSE), [`LICENSE-APACHE`](LICENSE-APACHE), and [`NOTICE`](NOTICE).
