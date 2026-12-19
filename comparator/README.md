# Comparing the 23 statements

[Challenge.lean](Challenge.lean) gives the statements independently of their proofs. Its 23 open bodies are deliberate. The solution is in [the Lean library](../lean/MixedMT/Paper/Statements.lean). [comparator.json](comparator.json) selects the theorems and allows only `propext`, `Classical.choice` and `Quot.sound`. Explicit mathematical hypotheses remain part of each statement.

## How to verify

1. Create an empty directory and copy in `MixedMT.lean`, the `MixedMT/` directory, `lean-toolchain` and `lake-manifest.json` from [lean](../lean/). Copy `Challenge.lean`, `comparator.json` and `lakefile.toml` from this directory.
2. In the new directory, with the pinned Lean installation and Linux sandbox support available, run

   ```sh
   export PATH="$(lean --print-prefix)/bin:$PATH"
   lake comparator --config=comparator.json
   lake comparator --config=comparator.json --paranoid
   ```

   Each successful run ends with `Your solution is okay!`. The second mode checks the export with additional kernels.

## Selecting NanoDa 0.4.32

For a separate run with a particular installation of NanoDa 0.4.32, copy the configuration to `comparator-nanoda.json` and replace `"enable_nanoda": true` with

```json
"external_kernels": {"nanoda": ["/absolute/path/to/nanoda_bin"]}
```

Use the absolute path of that executable. Run

```sh
lake comparator --config=comparator-nanoda.json
```

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see LICENSE.
