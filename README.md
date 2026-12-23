# The Mumford–Tate Conjecture Holds at the Prime 2 for Mixed Motives

**Author:** Dave Goel (ORCID: [0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** v3  
**Permanent record:** https://mathpreprints.org/SXYLX.SVPYZ  
**Preprint (Zenodo, v3):** https://doi.org/10.5281/zenodo.25564212  
**Zenodo (all versions):** https://doi.org/10.5281/zenodo.25394384  
**Hexagon:** https://hexagonmath.org/2612.04102  

## Abstract

Let K be a finitely generated subfield of ℂ and M a mixed Nori motive over K, for instance the relative cohomology of a pair of algebraic varieties over K, possibly open or singular. We prove that rational Hodge classes in the realizations of M are absolute Hodge: their conjugates under every automorphism of ℂ are again Hodge classes, compatibly in algebraic de Rham cohomology and in 2-adic étale cohomology. We prove the Mumford–Tate conjecture for M at the prime 2: the identity component of the Zariski closure of the 2-adic Galois image is the 2-adic scalar extension of the mixed Mumford–Tate group, including its unipotent radical, and the full 2-adic Galois group, with its group of components, is determined by one rational group. As a consequence, for cycles homologous to zero on a smooth projective variety over K, the kernel of Griffiths' complex Abel–Jacobi map on any finite list of cycles equals, integrally, the kernel of the 2-adic Abel–Jacobi map with values in the torsion-free quotient of 2-adic cohomology; in particular a cycle has non-torsion complex Abel–Jacobi image if and only if its 2-adic image is non-torsion, and an extension of motives splits as mixed Hodge structures if and only if it splits 2-adically. At an odd prime ℓ the same statements hold only under two explicit hypotheses on the odd-prime comparison machinery that we use; these are not proved here, and we isolate exactly where they enter.

## Files

- `paper/mixed_motives_absolute_hodge_2_adic_mumford_tate_v3.pdf` — Frozen `v3` manuscript PDF (27 pages).
- `paper/mixed_motives_absolute_hodge_2_adic_mumford_tate_v3.tex` — Standalone public LaTeX source for `v3`.
- `lean/`, `comparator/` — Pure-Mathlib Lean 4 companion and `lake comparator` challenge harness (pinned at tag [`v2`](https://github.com/david44hello/paper_mixed-motives-absolute-hodge-2-adic-mumford-tate/tree/v2/lean), Apache License 2.0).
- Earlier releases: tags [`v1`](https://github.com/david44hello/paper_mixed-motives-absolute-hodge-2-adic-mumford-tate/tree/v1) and [`v2`](https://github.com/david44hello/paper_mixed-motives-absolute-hodge-2-adic-mumford-tate/tree/v2).

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_mixed-motives-absolute-hodge-2-adic-mumford-tate/tree/v2/lean (checked with `lake comparator` using `nanoda` 0.4.32). All 23 checked statements (the realization-data deductions of Theorems A, B, 4.2, 5.1, and 8.1, Corollaries C, D, 3.5, 4.8, 8.3, and 9.1, Proposition 6.3, Proposition 7.2, Lemmas 4.4, 4.5, and 4.7, Section 7.3, and Remark 1.1) are proved from explicit typed realization-data interface structures encoding the cited results, the prime conditions of Table 1 including the odd-prime hypotheses, and the paper's unformalized geometric, analytic, comparison-data, and measurement-test constructions, passed as theorem inputs (not formalized in Lean, and not custom Lean axioms). Instantiation of the realization-data interface structures for actual mixed Nori motives, the geometric and analytic constructions of comparison data, measurement tests, and periods, and the unconditional motivic statements of Theorems A, B, 4.2, 5.1, and 8.1, Corollaries C, D, 3.5, 4.8, 8.3, and 9.1, Propositions 6.3 and 7.2, and Lemmas 4.4–4.7 are not formalized as stated.

The Lean folder at tag `v2` also holds 33 auxiliary declarations listed in `lean/CLAIM_MAP.tsv`, separate from these 23 compared theorems.

## Rights

- **Manuscript and LaTeX source (`paper/`):** Copyright © 2026 Dave Goel. All rights reserved.
- **Lean 4 formalization and comparator harness (`lean/`, `comparator/`):** Licensed under the Apache License, Version 2.0; see [`LICENSE`](LICENSE), [`LICENSE-APACHE`](LICENSE-APACHE), and [`NOTICE`](NOTICE).

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v3`** — [`timestamps/v3/TIMESTAMP_PROOF.md`](timestamps/v3/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v3/SHA256SUMS.txt`](timestamps/v3/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-23 11:49:07 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981310** (`2026-12-23 13:40:58 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
