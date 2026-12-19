# Lean proofs for the mixed Mumford–Tate comparison

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_mixed-motives-absolute-hodge-2-adic-mumford-tate).

Lean checks the deductions for Theorems A and B, Corollaries C and D, splitting and the period closures from explicit hypotheses on the realizations. These include prior theorems and parts of the paper's geometric and analytic arguments. The development uses subgroups in a common marking and integral and p-adic linear maps. Constructing these data from mixed Nori motives remains outside the formalization.

The odd-prime conditions follow Table 1. Neither condition enters the dyadic or de Rham comparison. The [guide](WHAT_TO_READ.md) explains the hypotheses, scope and checks.

## How to verify

Install [elan](https://lean-lang.org/install/), Lean's toolchain manager. Keep the adjacent `comparator/` folder in place. From this folder run

```sh
bash scripts/check.sh
```

The command obtains the pinned Mathlib dependencies, checks the statement hashes, scans the sources, builds the proofs and verifies the [axiom report](AUDIT.md). Its final lines are

```text
Audited 56 distinct declarations across 56 mapped rows (0 unmapped).
PASS Published AUDIT.md matches the permitted axiom reports.
PASS Build, source scan and mapped declaration audit.
```

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see LICENSE.
