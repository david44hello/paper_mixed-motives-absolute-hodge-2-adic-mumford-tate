# Kernel axiom audit

Lean reported dependencies for 56 distinct declarations in 56 mapped rows of CLAIM_MAP.tsv. Rows without a declaration: 0.

The permitted kernel axioms are `propext`, `Classical.choice` and `Quot.sound`. CLAIM_MAP.tsv describes the scope of each statement.

| Lean declaration | CLAIM_MAP.tsv lines | Kernel axioms |
| --- | --- | --- |
| `MixedMT.Columns.allDepths` | 27 | `Classical.choice`, `Quot.sound`, `propext` |
| `MixedMT.Columns.eventuallyClose` | 41 | `Classical.choice`, `Quot.sound`, `propext` |
| `MixedMT.Columns.fixedFromTests` | 28 | `Classical.choice`, `Quot.sound`, `propext` |
| `MixedMT.Columns.fixedOnReturn` | 43 | `Classical.choice`, `Quot.sound`, `propext` |
| `MixedMT.Columns.markCount` | 29 | `Classical.choice`, `Quot.sound`, `propext` |
| `MixedMT.Columns.saturationIndex` | 42 | `Classical.choice`, `Quot.sound`, `propext` |
| `MixedMT.DetQuotient.compare_quotient` | 51 | `Classical.choice`, `Quot.sound`, `propext` |
| `MixedMT.DetQuotient.inclusion_injective` | 48 | `Classical.choice`, `Quot.sound`, `propext` |
| `MixedMT.DetQuotient.lift_independence` | 47 | `Classical.choice`, `Quot.sound`, `propext` |
| `MixedMT.DetQuotient.natural` | 49 | `Classical.choice`, `Quot.sound`, `propext` |
| `MixedMT.DetQuotient.recover` | 50 | `Classical.choice`, `Quot.sound`, `propext` |
| `MixedMT.DetQuotient.stabilizes_line_iff` | 36 | `Classical.choice`, `Quot.sound`, `propext` |
| `MixedMT.Equations.annihilator` | 34 | `Quot.sound`, `propext` |
| `MixedMT.Equations.plucker` | 37 | `Classical.choice`, `Quot.sound`, `propext` |
| `MixedMT.Equations.stabilizer` | 35 | `Classical.choice`, `Quot.sound`, `propext` |
| `MixedMT.Estimates.dyadicReturn` | 40 | `Classical.choice`, `Quot.sound`, `propext` |
| `MixedMT.Estimates.oddPackets` | 30 | `Classical.choice`, `Quot.sound`, `propext` |
| `MixedMT.Hilbert.specialize` | 39 | `Classical.choice`, `Quot.sound`, `propext` |
| `MixedMT.IndexTwo.betti_order` | 55 | `Classical.choice`, `Quot.sound`, `propext` |
| `MixedMT.IndexTwo.dyadic_order` | 56 | `Classical.choice`, `Quot.sound`, `propext` |
| `MixedMT.IndexTwo.local_zero_iff` | 57 | `Classical.choice`, `Quot.sound`, `propext` |
| `MixedMT.Orbit.annihilator_baseChange` | 32 | `Classical.choice`, `Quot.sound`, `propext` |
| `MixedMT.Orbit.orbitSpan` | 33 | `Classical.choice`, `Quot.sound`, `propext` |
| `MixedMT.Polarized.direct_summand` | 44 | `Classical.choice`, `Quot.sound`, `propext` |
| `MixedMT.Polarized.pure_transport` | 45 | `Classical.choice`, `Quot.sound`, `propext` |
| `MixedMT.Readings.entropyBounds` | 31 | `Classical.choice`, `Quot.sound`, `propext` |
| `MixedMT.Shear.bounded` | 26 | `Classical.choice`, `Quot.sound`, `propext` |
| `MixedMT.Shear.entry` | 25 | `Classical.choice`, `Quot.sound`, `propext` |
| `MixedMT.aj_lattice_intersection` | 53 | `Classical.choice`, `Quot.sound`, `propext` |
| `MixedMT.aj_tmul_eq_zero_iff` | 54 | `Classical.choice`, `Quot.sound`, `propext` |
| `MixedMT.arrowTransport` | 4 | `Classical.choice`, `Quot.sound`, `propext` |
| `MixedMT.comparisonFromBands` | 38 | `Classical.choice`, `Quot.sound`, `propext` |
| `MixedMT.corollary3_5` | 2 | `propext` |
| `MixedMT.corollary4_8` | 7 | `Classical.choice`, `Quot.sound`, `propext` |
| `MixedMT.corollary9_1_1` | 21 | `Classical.choice`, `Quot.sound`, `propext` |
| `MixedMT.corollary9_1_2` | 22 | `Classical.choice`, `Quot.sound`, `propext` |
| `MixedMT.corollary9_1_3` | 23 | `Classical.choice`, `Quot.sound`, `propext` |
| `MixedMT.corollary9_1_4` | 24 | `Classical.choice`, `Quot.sound`, `propext` |
| `MixedMT.corollaryC` | 15 | `Classical.choice`, `Quot.sound`, `propext` |
| `MixedMT.corollaryD` | 20 | `Classical.choice`, `Quot.sound`, `propext` |
| `MixedMT.graphComparison` | 13 | `Classical.choice`, `Quot.sound`, `propext` |
| `MixedMT.lineResidue` | 3 | `propext` |
| `MixedMT.numberFieldTransport` | 12 | `Classical.choice`, `Quot.sound`, `propext` |
| `MixedMT.orbitDescent` | 5 | `Classical.choice`, `Quot.sound`, `propext` |
| `MixedMT.periods` | 19 | `Classical.choice`, `Quot.sound`, `propext` |
| `MixedMT.persistence` | 9 | `Classical.choice`, `Quot.sound`, `propext` |
| `MixedMT.projectedHodgeVector` | 46 | `Classical.choice`, `Quot.sound`, `propext` |
| `MixedMT.sectionAfterExtension` | 52 | `Classical.choice`, `Quot.sound`, `propext` |
| `MixedMT.splitting` | 11 | `Classical.choice`, `Quot.sound`, `propext` |
| `MixedMT.theorem4_2` | 6 | `Classical.choice`, `Quot.sound`, `propext` |
| `MixedMT.theorem5_1` | 8 | `Classical.choice`, `Quot.sound`, `propext` |
| `MixedMT.theorem8_1_1` | 16 | `Classical.choice`, `Quot.sound`, `propext` |
| `MixedMT.theorem8_1_2` | 17 | `Classical.choice`, `Quot.sound`, `propext` |
| `MixedMT.theorem8_1_3` | 18 | `Classical.choice`, `Quot.sound`, `propext` |
| `MixedMT.theoremA` | 10 | `Classical.choice`, `Quot.sound`, `propext` |
| `MixedMT.theoremB` | 14 | `Classical.choice`, `Quot.sound`, `propext` |
