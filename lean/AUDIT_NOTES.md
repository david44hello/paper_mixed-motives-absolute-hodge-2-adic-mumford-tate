# Reading the claim map

The numbered references in [CLAIM_MAP.tsv](CLAIM_MAP.tsv) use the December 18, 2026 first edition of *The Mumford–Tate Conjecture Holds at the Prime 2 for Mixed Motives*. The source locations refer to the TeX of v1. The PDF has MD5 `64b37ecaba74cc3e495c620f330cba5b`. The TeX has SHA-256 `eacb3b8c42cebb49de6bef4b4bd790d0f548ae6a2f6a71da6c55109be0d003f6`.

The table indexes mathematical statements. Some rows represent parts of the same argument or a consequence stated in two places. Each row gives the scope of that declaration. **Proved given** identifies an implication with inputs listed in [the guide](WHAT_TO_READ.md). A row for a calculation, a linear algebra lemma or an example concerns exactly that step. The remaining geometric constructions, analytic estimates and comparison identifications in the guide are unformalized.

[The kernel report](AUDIT.md) is generated from the named declarations. From a configured checkout in this directory, `python3 scripts/audit.py --markdown` writes the same report to standard output.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see LICENSE.
