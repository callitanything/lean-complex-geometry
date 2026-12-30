# Complex geometry in Lean

This Lean 4 library formalizes the [Enriques–Kodaira classification of compact complex surfaces](MainTheorems.md#ten-classes-of-compact-complex-surfaces). It also covers compact Riemann surfaces and coherent sheaves on complex manifolds.

## Selected results

- **[The ten classes of compact complex surfaces](ComplexGeometry/Surface/Classification/EnriquesKodaira.lean).** For every compact connected complex surface, all minimal models belong to exactly one common class. The class can be read off from the Kodaira dimension and first Betti number of the original surface, using the first positive degree with a nonzero plurigenus to distinguish K3 from Enriques surfaces. Outside the rational and positive-genus ruled cases, there is a unique biholomorphism compatible with the contractions.

- **Compact complex surfaces of algebraic dimension one.** Every such connected surface admits an [elliptic fibration](MainTheorems.md#compact-complex-surfaces-of-algebraic-dimension-one). Its Kodaira dimension and first Betti number determine which of [six types](MainTheorems.md#classification-of-the-minimal-model) occurs on every minimal model.
- **Compact relatively minimal elliptic surfaces.** The [canonical bundle formula](MainTheorems.md#canonical-bundle-formula-for-relatively-minimal-compact-elliptic-surfaces) accounts for multiple fibres and gives criteria for Kodaira dimensions zero and one. The [Euler characteristic criterion](MainTheorems.md#euler-characteristic-and-local-triviality-of-a-relatively-minimal-compact-elliptic-surface) distinguishes smooth fibre supports from local triviality. [Kodaira’s fibre classification](MainTheorems.md#kodaira-fibre-types) gives the type and multiplicities of every fibre divisor.
- **Compact complex surfaces.** [Linear and quadratic growth of the plurigenera](MainTheorems.md#growth-of-plurigenera-on-compact-complex-manifolds) characterize properly elliptic surfaces and surfaces of general type. The [topological Euler characteristic](MainTheorems.md#euler-numbers-of-compact-complex-surfaces) is positive in general type. The [divisor formulas](MainTheorems.md#effective-divisors-on-compact-complex-surfaces) cover local intersection multiplicities and arithmetic adjunction, including nonreduced divisors.
- **[Holomorphic line bundles on compact Riemann surfaces](MainTheorems.md#line-bundles-on-compact-riemann-surfaces).** Riemann–Roch computes the Euler characteristic from the degree and genus. Serre duality identifies the dual of the first cohomology group via residues.
- **Complex manifolds.** The [proper mapping and finiteness theorems](MainTheorems.md#analytic-sets-and-coherent-sheaves-on-complex-manifolds) cover images of analytic sets, coherence of higher direct images and finite-dimensionality of coherent sheaf cohomology on compact manifolds.
- **[Harmonic representatives and the Dolbeault index](MainTheorems.md#harmonic-representatives-and-the-dolbeault-index).** On a compact Hermitian manifold, each cohomology class of a locally free sheaf of fixed finite rank has a unique harmonic representative for a chosen bundle metric. The index of the even-to-odd Dolbeault operator equals the Euler characteristic of the sheaf.
- **[Hirzebruch–Riemann–Roch and Noether's formula](MainTheorems.md#hirzebruchriemannroch-and-noethers-formula).** The [optional package](hrr/README.md) computes the Euler characteristic of a locally free sheaf of fixed finite rank on a compact complex manifold of any dimension. On surfaces this gives Noether's formula and the Euler characteristics 24 and 12 for K3 and Enriques surfaces.
- **[Line bundles on compact complex manifolds](MainTheorems.md#serre-duality-for-line-bundles-on-compact-complex-manifolds).** Serre duality identifies the cohomology in each degree with the dual of the complementary group for the canonical bundle twisted by the dual line bundle. Cohomology vanishes above the complex dimension.

See [Main theorems](MainTheorems.md) for precise hypotheses, formulas and links to the Lean proofs. For individual imports, see the [directory guide and migration table](MIGRATION.md).

## What is missing?

These are planned results and gaps in the public library. Some special cases are already available.

- **Dolbeault cohomology on complex manifolds.** Extend the [comparison for $(0,q)$-forms on compact manifolds](MainTheorems.md#harmonic-representatives-and-the-dolbeault-index) to $(p,q)$-forms and noncompact manifolds. Give direct access to the orthogonal decomposition of smooth forms with bundle coefficients on compact Hermitian manifolds.
- **Cohomology of compact complex manifolds.** Extend the [real de Rham comparison in degree one](ComplexGeometry/Manifold/OneForm/Cohomology/FirstDeRham.lean) to all degrees. Construct the Frölicher spectral sequence and Bott–Chern cohomology, with their comparison maps.
- **Hodge theory on compact Kähler manifolds.** Prove the Kähler identities, Hodge decomposition and symmetry, the $\partial\bar\partial$ lemma, hard Lefschetz and the Hodge index theorem for compact Kähler surfaces.
- **Kodaira vanishing and embedding on compact complex manifolds.** Prove the Bochner–Kodaira–Nakano identity, vanishing for the canonical bundle twisted by a positive line bundle, and projective embedding by sufficiently high powers of a positive line bundle. Compact Riemann surfaces already have [vanishing for the canonical bundle twisted by a positive-degree line bundle](ComplexGeometry/Curve/Canonical/CurveCanonicalDegree.lean) and [jet interpolation](ComplexGeometry/Curve/LinearSeries/Interpolation.lean).
- **Serre duality for higher-rank bundles on compact complex manifolds.** Express the [ANNS pairing](vendor/ANNS/ChapterIII/SerreSheafDuality.lean) in terms of locally free sheaves and their canonical twists in this library. Identify the dualizing sheaf and prove duality on compact effective Cartier divisors, including nonreduced divisors.
- **Characteristic classes and index formulas.** Compare Chern–Weil classes with integral Chern classes after change of coefficients. Extend the [identification of the top tangent Chern number with the Euler characteristic](hrr/ComplexGeometryHRR/SurfaceEulerChern.lean) from surfaces to arbitrary dimension and work out the explicit threefold Riemann–Roch formulas.
- **Coherent sheaves and proper maps.** Extend the direct image results to singular analytic spaces and prove cohomology and base change for proper flat families over smooth curves under local constancy of fibre cohomology dimensions.
- **Class VII surfaces with $b_2=0$.** Prove that every minimal surface in this case is a Hopf or an Inoue surface. The ten-class theorem identifies class VII by Kodaira dimension and first Betti number.

## Contributing

We welcome proofs, mathematical references, examples and corrections. See the [contribution guide](CONTRIBUTING.md) and [open issues](https://github.com/callitanything/lean-complex-geometry/issues). For a substantial proof, please discuss the statement and the first lemma before starting.

## Getting started

Use elan, Git and Python 3.11 or later. Run the following commands from this directory. Lake resolves the fixed dependencies on first use.

```sh
python3 -I check.py --cache
```

The command fetches the required Mathlib cache, builds the library, audits axioms and checks examples. For subsequent checks run `python3 -I check.py`. Add `--timings` to see which stage is running and how long each takes. Use `lake build` for an incremental build. Import `ComplexGeometry` or an individual module. For example, after the first build the following commands work in a Lean file in the package.

```lean
import ComplexGeometry
open ComplexGeometry

#check LineCocycle.exists_elliptic_dual_formula
#check enriques_kodaira_classification
#check LineCocycle.intersectionNumber_eq_sum_localIntersection
#check IsCoherent.higherDirectImage
```

Lean is fixed by [lean-toolchain](lean-toolchain). The core package's only direct Lake dependency is Mathlib, pinned in [lakefile.toml](lakefile.toml) and [lake-manifest.json](lake-manifest.json). Selected third-party Lean sources are included and built here. See [origins, changes and licenses](vendor/README.md).

## Using the library

The main Lake package in `lean-complex-geometry` is `complex_geometry`. To use it in another Lake project, add the following to the `lakefile.toml` of that project.

```toml
[[require]]
name = "complex_geometry"
git = "https://github.com/callitanything/lean-complex-geometry"
rev = "<commit>"
```

Replace `<commit>` with the full hash of the revision you are using. Match the Lean and Mathlib versions in [lean-toolchain](lean-toolchain) and [lakefile.toml](lakefile.toml). In the consuming project run `lake update complex_geometry`, then `lake exe cache get` for Mathlib and `lake build`. This package has no binary cache, so the first build compiles the modules you import and their dependencies in this repository.

The vendored libraries `ANNS`, `ComplexAnalysis`, `Oka`, `PaperLib`, `SeveralComplexVariables`, `TauCeti` and `ToMathlib` keep their upstream module names. Modules with the same name from an upstream package conflict with them. A project that depends on this package should therefore not also depend on those upstream packages.

The [optional package](hrr/README.md) provides the cohomological Atiyah–Singer theorem, Hirzebruch–Riemann–Roch and Noether's formula. Both packages are in the same Git checkout. The commands above and `import ComplexGeometry` build only the core.

## Verification

[check.py](check.py) builds the core library, checks the module inventory, runs [examples](Tests/Examples.lean) and [surface examples](Tests/SurfaceExamples.lean), and [audits declarations](Tests/Axioms.lean) for transitive axioms. The permitted axioms are `propext`, `Classical.choice` and `Quot.sound`. Add `--verbose` to inspect named reports or `--replay` to run the toolchain's `leanchecker` on every local core module. The two example files run in sequence by default. Pass `--example-jobs 2` to run them concurrently with two Lean threads each, as in CI. The examples include a concrete torus, a scalar Hopf surface and a punctured coordinate domain in complex dimension three.

The optional `--replay` runs a single checker process over the core library. It can use substantially more memory than a regular build. An earlier run was stopped under memory pressure after the checker reached about 17 GiB of resident memory. A successful regular build does not imply that replay has run.

## Licensing

Copyright 2026 callitanything. The original code and documentation in this repository are licensed under the [Apache License, Version 2.0](LICENSE). Third-party materials retain their respective licenses and attribution. See the [source and license inventory](vendor/README.md) and the [license for the adapted extraction tools](scripts/LICENSE).
