# Complex geometry in Lean

This Lean 4 library formalizes the classification of compact complex surfaces and theorems on complex manifolds of arbitrary dimension. It builds on Mathlib.

[Theorem statements and proofs](MainTheorems.md) · [Conventions](Conventions.md) · [Related topics](RelatedTopics.md) · [Getting started](#getting-started) · [First examples](FirstSteps.md) · [Using the library](#using-the-library) · [Contributing](CONTRIBUTING.md)

## Selected results

- **[Enriques–Kodaira classification](MainTheorems.md#ten-classes-of-compact-complex-surfaces).** Every compact connected complex surface has a minimal model. All its minimal models belong to the same class. Numerical invariants of the original surface distinguish the ten classes.
- **[Hirzebruch–Riemann–Roch](MainTheorems.md#hirzebruchriemannroch-and-noethers-formula).** For a holomorphic vector bundle $E$ of fixed finite rank on a compact complex manifold $X$ of any dimension, $\chi(X,E)=\int_X \mathrm{ch}(E)\cdot \mathrm{td}(T_X)$. This requires no Kähler hypothesis. On surfaces it gives Noether’s formula, and on threefolds explicit formulas in Chern numbers. In every dimension $\int_X c_n(T_X)$ is the topological Euler characteristic. The proof applies the Atiyah–Singer index theorem of [Lean-Atiyah-Singer](#acknowledgments).
- **[Kodaira’s classification of elliptic fibers](MainTheorems.md#kodaira-fiber-types).** Every fiber of a relatively minimal compact elliptic surface has a unique Kodaira type. The classification gives the multiplicity of each component, even for fibrations without a section.
- **[Dolbeault’s theorem and harmonic representatives](MainTheorems.md#harmonic-representatives-and-the-dolbeault-index).** On a compact complex manifold $X$, $(p,q)$-forms with values in a holomorphic bundle $E$ of fixed finite rank compute the cohomology $H^q(X,\Omega_X^p\otimes E)$, and scalar $(p,q)$-forms compute $H^q(X,\Omega_X^p)$. Hermitian metrics give each class a unique harmonic representative. The analysis is that of [ANNS Lean](#acknowledgments), compared here with the sheaves and cohomology of this library.
- **[Hodge theory on compact Kähler manifolds](MainTheorems.md#hodge-decomposition).** The Hodge decomposition, the [$\partial\bar\partial$-lemma](MainTheorems.md#the-del-delbar-lemma), the [hard Lefschetz theorem](MainTheorems.md#the-hard-lefschetz-theorem) and, on connected surfaces, the [Hodge index theorem](MainTheorems.md#the-hodge-index-theorem). The [Lefschetz theorem on (1,1)-classes](MainTheorems.md#the-lefschetz-theorem-on-11-classes) requires no Kähler hypothesis. The orthogonal decomposition and the Kähler identities come from [ANNS Lean](#acknowledgments).
- **[Kodaira and Nakano vanishing](MainTheorems.md#kodaira-and-nakano-vanishing).** For a holomorphic line bundle $L$ with a metric of positive curvature on a compact complex manifold $X$ of dimension $n$, $H^q(X,\Omega_X^p\otimes L)=0$ for $p+q\gt n$. In particular $H^q(X,K_X\otimes L)=0$ for $q\gt 0$. The Fubini–Study metric on the Riemann sphere is an example. The proof uses the Bochner–Kodaira–Nakano identity of [ANNS Lean](#acknowledgments).
- **[Chern forms of a connection](MainTheorems.md#chern-forms-of-a-connection).** On a compact smooth manifold the homogeneous parts of $\det(1+\frac{i}{2\pi}\Omega)$, where $\Omega$ is the curvature of a connection, represent the topological Chern classes of the bundle.
- **[De Rham’s theorem with integral periods](MainTheorems.md#de-rham-cohomology-and-periods).** On a Hausdorff, σ-compact smooth manifold, integration identifies de Rham cohomology in every degree with the additive functions on integral singular homology, for real and complex values.
- **[Serre duality](MainTheorems.md#serre-duality-on-compact-complex-manifolds).** For a locally free sheaf $\mathcal F$ of fixed finite rank on a compact Hausdorff complex manifold $X$ of dimension $n$, integration gives a perfect pairing of $H^q(X,\mathcal F)$ with $H^{n-q}(X,\Omega_X^n\otimes\mathcal F^\vee)$ for $0\le q\le n$. This requires no Kähler hypothesis. The duality isomorphism is transferred from [ANNS Lean](#acknowledgments). The identification with cup product and trace is proved here.
- **[Remmert’s proper mapping theorem and Grauert’s direct image theorem](MainTheorems.md#analytic-sets-and-coherent-sheaves-on-complex-manifolds).** For proper holomorphic maps between complex manifolds, analytic sets have analytic images and coherent sheaves have coherent higher direct images. Both are transferred from [ANNS Lean](#acknowledgments).

Use `import ComplexGeometry` for the core results. These include [Riemann–Roch for line bundles on curves](FirstSteps.md#the-riemann-sphere-and-its-square). Hirzebruch–Riemann–Roch and Noether’s formula use `import ComplexGeometryHRR` from the [optional package](hrr/README.md), which includes the Atiyah–Singer index theorem.

## What is missing?

The [open roadmap issues](https://github.com/callitanything/lean-complex-geometry/issues?q=is%3Aissue%20is%3Aopen%20label%3Aroadmap) describe what remains to be formalized and which special cases are available.

- **[Class VII surfaces without curves](https://github.com/callitanything/lean-complex-geometry/issues/18).** Prove that a class VII surface with $b_2=0$ and no curves is an Inoue surface. The [case with a curve](MainTheorems.md#hopf-surfaces) gives a Hopf surface.
- **[Kodaira embedding](https://github.com/callitanything/lean-complex-geometry/issues/11).** For a positive line bundle $L$ on a compact complex manifold $X$, embed $X$ by high powers of $L$. The [vanishing of $H^q(X,K_X\otimes L)$](MainTheorems.md#kodaira-and-nakano-vanishing) for $q\gt 0$ is proved.
- **[Dolbeault and de Rham cohomology](https://github.com/callitanything/lean-complex-geometry/issues/9).** On compact manifolds the [comparison for $(p,q)$-forms with values in a holomorphic bundle](MainTheorems.md#harmonic-representatives-and-the-dolbeault-index) is available, and so is the [de Rham comparison](MainTheorems.md#de-rham-cohomology-and-periods) for smooth manifolds. The Dolbeault comparison on noncompact complex manifolds is not planned at present.
- **[Singular analytic spaces](https://github.com/callitanything/lean-complex-geometry/issues/16).** The extension of the proper mapping theorems to singular spaces is not planned at present. Prove [cohomology and base change](https://github.com/callitanything/lean-complex-geometry/issues/17) over smooth curves for flat coherent sheaves with locally constant fiber cohomology dimensions.

## Getting started

With elan, Git and Python 3.11 or later installed, run the following command from the repository root. Lake resolves the fixed dependencies on first use.

```sh
python3 -I check.py --cache
```

This fetches the Mathlib cache, builds the core, audits axioms, checks examples, and compares the public interface with its recorded baseline. Use `python3 -I check.py` for subsequent checks or `lake build` for an incremental build. Add `--timings` to the checker to see the time spent in each stage.

After the first build, try these declarations in a Lean file in the package. [Find a worked example](FirstSteps.md#find-a-worked-example) for topics ranging from the cohomology of a line bundle to the classification of a surface. For individual imports, see the [module guide](MIGRATION.md#explore-the-library).

```lean
module
import ComplexGeometry
open ComplexGeometry

#check enriques_kodaira_classification
#check IsEllipticFibration.kodaira_fiber_classification
#check typedDolbeaultEquiv
#check IsCoherent.higherDirectImage
```

To look up a fully qualified name, search the selected declarations for the [core](Tests/interface.txt) or the [optional package](hrr/Tests/interface.txt). These lists cover the main results and related operations. The [migration guide](MIGRATION.md#update-arguments-and-coefficient-types) describes changes to arguments, coefficient types and imports.

Before version 1.0, names and types of declarations can change without deprecated aliases. Pin a commit when you depend on the library.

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

For the [optional package](hrr/README.md#use-the-theorem), use `complex_geometry_hrr` and `subDir = "hrr"` at the same revision. The core alone does not build the index theorem.

## Verification

[check.py](check.py) builds the core library, checks the module inventory, runs [examples](Tests/Examples.lean) and [surface examples](Tests/SurfaceExamples.lean), and [audits declarations](Tests/Axioms.lean) for transitive axioms. The permitted axioms are `propext`, `Classical.choice` and `Quot.sound`. Add `--verbose` to inspect named reports or `--replay` to run the toolchain's `leanchecker` on every local core module. The two example files run in sequence by default. Pass `--example-jobs 2` to run them concurrently. Each process gets two threads by default, as in CI. If you set `LEAN_NUM_THREADS`, each gets half that value rounded down, with a minimum of one. The examples include a concrete torus, a scalar Hopf surface and a punctured coordinate domain in complex dimension three.

The [interface check](scripts/interface.py) starts from the [core list](Tests/interface.txt) and the [optional list](hrr/Tests/interface.txt). It includes the library definitions used in their types. The [core](Tests/interface.json) and [optional](hrr/Tests/interface.json) baselines record outstanding findings during the refactoring. Passing the check allows these recorded findings. See the [contribution guide](CONTRIBUTING.md) for details.

With spare CPU and memory, use `--example-jobs 2 --overlap-interface` to start the interface check as soon as one example file passes. To start all three checks together, use `--example-jobs 2 --overlap-interface=immediate`. This can increase peak memory use because three processes load the library at once. In either mode the interface check inherits the full thread budget and each example keeps its half. All three checks must pass before replay can start.

The optional `--replay` runs a single checker process over the core library. It can use substantially more memory than a regular build. An earlier run was stopped under memory pressure after the checker reached about 17 GiB of resident memory. A successful regular build does not imply that replay has run.

## Acknowledgments

This library builds on Lean developments by others. Their sources are included here at fixed revisions, and several of the results above rest on them. The [source and license inventory](vendor/README.md) lists the revisions, the selected modules and the changes.

- **[ANNS Lean](https://github.com/takayuki-koike-math/anns-lean)** by Takayuki Koike formalizes his lecture notes *Complex Analytic Geometry and Dynamics on Analytic Neighborhood Spaces*. It supplies the analysis behind the results on compact complex manifolds: the Dolbeault isomorphism, harmonic representatives and the Hodge decomposition with bundle coefficients, the Kähler and Nakano identities, and Serre duality. It also supplies the theory of coherent analytic sheaves with the theorems of Oka, Cartan–Serre, Remmert and Grauert, the Ehresmann fibration theorem, and integral Chern classes of flat bundles. For these topics this library compares its own sheaves, bundles and cohomology with those of ANNS and transfers the theorems.
- **[TauCeti](https://github.com/TauCetiProject/TauCeti)** supplies differential forms and the Dolbeault complex on manifolds, Poincaré duality with the Thom and Euler classes, Sard’s theorem, quotient manifolds, residues and duality on Riemann surfaces, and the Fredholm theory of elliptic operators on vector bundles.
- **[Lean-Atiyah-Singer](https://github.com/alpha-squared-labs/Lean-Atiyah-Singer)** by Alpha Squared Labs supplies the index theorem used in the [optional package](hrr/README.md) for Hirzebruch–Riemann–Roch.
- **[lean-SCV](https://github.com/bjbraams/lean-SCV)** by Bastiaan J. Braams supplies analytic germs and Weierstrass division.
- **[formal-papers](https://github.com/google-deepmind/formal-papers)** by Google DeepMind supplies the extension theorem for Hartogs figures, and **[math](https://github.com/openai/math)** by OpenAI the finite-dimensionality of spaces of sections on compact manifolds.
- **[Mathlib](https://github.com/leanprover-community/mathlib4)** is the foundation of all of the above.

If you use a result that rests on one of these projects, please cite that project as well.

## Use of AI

The maintainer used GPT-6.3 Astra as the main AI assistant for the initial Lean implementation, with additional help from Claude Opus 5.6 and Claude Fable 5.2.

Lean checks proofs against their formal statements. Whether the definitions, hypotheses and conclusions capture the intended mathematics requires separate review.

## Contributing

You can help [improve existing proofs](https://github.com/callitanything/lean-complex-geometry/issues/22) by simplifying arguments, removing unnecessary hypotheses or speeding up checks. Before starting a new theorem, please discuss the statement and the first lemma. See the [contribution guide](CONTRIBUTING.md).

## Licensing

Copyright 2026 callitanything. The original code and documentation in this repository are licensed under the [Apache License, Version 2.0](LICENSE). Third-party materials retain their respective licenses and attribution. See the [source and license inventory](vendor/README.md) and the [license for the adapted extraction tools](scripts/LICENSE).
