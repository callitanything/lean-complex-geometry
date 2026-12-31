# Contributing to Complex geometry in Lean

We especially welcome improvements to existing proofs. The [refactoring issue](https://github.com/callitanything/lean-complex-geometry/issues/22) covers both the core library and the optional Riemann–Roch package.

## Improve a proof

Start with one declaration and a concrete problem.

- If two proofs repeat the same argument, extract a lemma and use it in both.
- If a hypothesis seems unnecessary, try dropping it and check the callers.
- If a proof is slow to check, narrow its imports or simplify the expensive step. Compare timings under the same conditions.

Please keep existing names and statements stable where possible. For a larger refactor, agree on the scope in an issue first. Development can be ahead of the public version. Discuss changes to shared definitions or dependency versions before implementing them.

Reports are welcome too. Include the revision, declaration name and a small example or a precise reference that shows the problem. Small documentation fixes can go straight to a pull request.

## Propose a theorem or reuse a proof

Check the [main theorems](MainTheorems.md) and [open issues](https://github.com/callitanything/lean-complex-geometry/issues). Before starting a new proof, discuss the statement, hypotheses, reference and proposed Lean declaration with the maintainer.

If a proof already exists elsewhere, link to the declaration at a specific revision. Agree on the scope of the import, check the license and pinned versions, and prove the comparison between definitions in Lean. Record the source, revision, license, adaptations and reproduction steps in [vendor/README.md](vendor/README.md).

## Check a Lean change

Follow [Getting started](README.md#getting-started) with the pinned [Lean](lean-toolchain) and [Mathlib](lake-manifest.json) versions. During development you can build a single module and its dependencies.

```sh
lake build +ComplexGeometry.Curve.LinearSeries.Interpolation
```

- Put core proofs in the [relevant subject directory](MIGRATION.md#explore-the-library). Add new public modules to [ComplexGeometry.lean](ComplexGeometry.lean).
- For a new public theorem in the core library, give a use case in [Examples](Tests/Examples.lean) or [SurfaceExamples](Tests/SurfaceExamples.lean) and add a `#print axioms` entry to [Axioms](Tests/Axioms.lean). The optional package has its own [HRR tests](hrr/Tests/HRR.lean).
- The checker permits only `propext`, `Classical.choice` and `Quot.sound` as axioms. It rejects proof placeholders, new axioms and `native_decide`, including the corresponding keywords in Lean comments.

## Submit a pull request

Describe the problem, what changed and any effects on existing users. Link the issue if there is one. Report the results of `python3 -I check.py` for Lean changes and also `python3 -I hrr/check.py` for the [optional package](hrr/README.md). If resources prevent a full run, list the checks you ran and what remains unverified.

For documentation, check links and compare statements with the Lean declarations. The [Check workflow](.github/workflows/check.yml) skips changes confined to Markdown and the root `CITATION.cff`.

Original code and documentation use the [Apache License 2.0](LICENSE). Preserve third-party notices and only submit material you have the right to contribute.
