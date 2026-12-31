# Contributing to Complex geometry in Lean

You can contribute a proof, a missing hypothesis, a reference to an existing formalization or an example that makes a theorem easier to use.

## Choose a first contribution

Check the [main theorems](MainTheorems.md) for existing proofs and the [open issues](https://github.com/callitanything/lean-complex-geometry/issues) for related work. Development can be ahead of the public snapshot. Before starting a proof, comment on the relevant issue with the part you plan to tackle.

The library proves the [ten-class theorem for compact complex surfaces](MainTheorems.md#ten-classes-of-compact-complex-surfaces). A class VII surface with $b_2=0$ that contains a curve [is a Hopf surface](MainTheorems.md#hopf-surfaces). The [case without curves](https://github.com/callitanything/lean-complex-geometry/issues/18) remains open in Lean. To help improve existing proofs, see the [review of the surface classification API](https://github.com/callitanything/lean-complex-geometry/issues/22).

Parent issues track larger goals. These two sub-issues show how to pick a task that fits in one pull request.

- For a linear algebra problem, [compare the Dolbeault symbol in coordinates](https://github.com/callitanything/lean-complex-geometry/issues/15) with the exterior powers of the eigenspace of type $(0,1)$. Exactness in the coordinate model is available.
- For a problem on the Riemann sphere, [compare the residue trace with integration](https://github.com/callitanything/lean-complex-geometry/issues/14). The issue specifies the cocycle convention and the sign to check.

For a new theorem, give the mathematical statement, hypotheses, a precise reference and a proposed Lean statement or module. Mention any definitions that other proofs would need to share. A single useful lemma makes a good first pull request. Small documentation corrections can go straight to a pull request.

If you find a problem, include the declaration name, the revision and a minimal example or the source passage that shows the discrepancy.

## Reuse a proof from another Lean project

We welcome contributions that reuse existing Lean proofs. Before starting a new proof, check the candidate libraries listed in the issue. If you find a relevant theorem, link to its declaration at a specific revision and explain how its hypotheses match the result we need.

Before adding files to [vendor/](vendor/README.md), agree on the revision and the scope of the import in the issue. Check that the license permits reuse here and that the proof works with our pinned versions of Lean and Mathlib. The only permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.

Prove in Lean that the definitions agree, or give the comparison maps and prove the properties needed to transfer the theorem. Record the source, revision, license, adaptations and reproduction steps in [vendor/README.md](vendor/README.md).

## Check a Lean change

Use the versions in [lean-toolchain](lean-toolchain) and [lake-manifest.json](lake-manifest.json). Follow [Getting started](README.md#getting-started) for the first build. During development you can build a single module and its dependencies, for example:

```sh
lake build +ComplexGeometry.Curve.LinearSeries.Interpolation
```

- Put new proofs in the [directory for their mathematical subject](MIGRATION.md#explore-the-library) under [ComplexGeometry](ComplexGeometry) and add new public modules to [ComplexGeometry.lean](ComplexGeometry.lean). Keep imports local to the results you use.
- State the hypotheses explicitly. A lemma with an extra assumption can be useful when its name and documentation make that dependence clear.
- Give a use case in [Tests/Examples.lean](Tests/Examples.lean) and add a `#print axioms` entry for each new public theorem to [Tests/Axioms.lean](Tests/Axioms.lean).
- The checker permits only `propext`, `Classical.choice` and `Quot.sound` as axioms. It rejects proof placeholders, new axioms and `native_decide`, including the corresponding keywords in Lean comments.
- Discuss changes to shared definitions or dependency versions before implementing them.

## Submit a pull request

Explain what the change proves, how it fits the larger goal and what remains. Link the issue if there is one. Run `python3 -I check.py` for a Lean change and report the result. For changes to [the optional package](hrr/README.md), also run `python3 -I hrr/check.py`. If resource limits prevent a full run, list the checks you ran and what is still unverified.

For documentation changes, check links and compare statements with the linked Lean declarations. The [Check workflow](.github/workflows/check.yml) skips pull requests and pushes to `main` that change only Markdown files or the root `CITATION.cff`. Changes to Lean code or build settings trigger the full check.

Original code and documentation in this project use the [Apache License 2.0](LICENSE). Preserve third-party notices and only submit material you have the right to contribute.
