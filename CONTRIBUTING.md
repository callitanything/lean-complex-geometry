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

## Keep rebuilds small

Lake rebuilds the modules that read the public part of a changed module, directly or through a chain of `public import`. A change to a comment or to the proof of a theorem does not change the public part, so it usually rebuilds one module. Modules that use `import all` also read the proofs. In a new module, write `public import` only for modules whose names occur in public statements or in the bodies of exposed definitions, including their proof fields. Use `import` for modules that only proofs need. `lake shake` reports imports that are unused or need not be public. It can miss a name used in a proof field of an exposed definition, so build after changing imports. An import reported as unused may also fix the order in which instances are tried, or provide a derived lemma.

[scripts/imports.py](scripts/imports.py) computes from the import lines how many core modules a public change rebuilds on average, and [check.py](check.py) fails above the [limit](Tests/imports.json). Pass module names to see the count for each of them. Lower the limit when an improvement is meant to last.

## Check changes to the public interface

The [core list](Tests/interface.txt) and the [optional list](hrr/Tests/interface.txt) contain fully qualified names, sorted with no duplicates. Choose the list by the module defining the declaration. For example, `ComplexGeometry.noether_formula` is in the optional package. Include the main results and the lemmas that describe the operations users need. The checker recursively adds project definitions and inductive types used in these statements. It excludes instance declarations from this traversal. It also tracks the core definitions needed by the optional package. An ordinary core check reads those names from the optional snapshot and needs no optional build.

The [Lean inspector](Tests/Interface.lean) examines named declarations of the project libraries. It skips private and generated implementation details, reserved names and kernel declarations outside the inventory. The [driver](scripts/interface.py) checks module coverage against the sources, accounts for exclusions and checks for missing or duplicate entries. The selection is a review list. A name's visibility also depends on the public imports of the module a user imports. Try the intended entry point in a file beginning with `module`.

The snapshots record the kind of each public declaration and the names flagged for unused arguments, data absent from the rest of the statement, recoverable proposition-valued instances, local bindings in theorem statements, short names from imported libraries, coordinate or product identifications, and missing documentation. The instance check stops at the first successful reconstruction per declaration. A finding records the declaration once even if several assumptions can be reconstructed. These checks are diagnostics. For example, a failed search does not prove a hypothesis is essential. Inspect the statement, examples and proof of every changed result. During refactoring, a passing check means the public findings match the reviewed inventory and internal counts remain within the limits. Run the driver with `--strict` for a check with no outstanding public findings.

A short name from an imported library is reported when it occurs in the part of a statement that a user writes, namely outside implicit and instance arguments and outside the types of instance binders. An argument counts as written when the type of the function does not show its binder. A name written only in a type ascription, such as `(⊤ : Submodule ℂ (H X))`, is not reported, because the elaborated statement keeps it only in an implicit argument. The [approved names](Tests/interface-exceptions.json) list each short name accepted in statements with its reason. An entry with `declarations` accepts the name only in those declarations. A public statement with a short name outside this list is a finding. The check fails for a finding that the snapshot does not record and for an approval that is not used.

The snapshot value `visibleInternal` is the number of unselected declarations in the inventory of a package that a file beginning with `module` can resolve after importing the root of that package. Each package counts its own declarations. The check fails when the number grows. Make a helper `private`, or keep its module out of the public imports. When the number falls, the check asks for the lower value, so later changes cannot use up the difference. The check also fails when a selected name cannot be resolved.

The [unresolved searches](Tests/interface-unresolved.json) are an explicit list of internal assumptions for which instance synthesis reached its limit. The checker compares the reported timeouts with this list and with a fingerprint for each reviewed assumption. The axiom audit covers these declarations. A timeout on a public declaration, a new timeout or a change of assumption fails the check. Before removing an entry, check that synthesis completed for that assumption. An earlier successful reconstruction in the same declaration can stop the search before it reaches that assumption. Editing the diagnostics or updating a snapshot cannot authorize a new timeout.

After building the affected libraries, run these commands from the package root to inspect proposed updates. Redirect output to a separate file if useful. The driver checks build freshness and never writes the snapshots itself.

```sh
python3 -I scripts/interface.py --hrr --snapshot
python3 -I scripts/interface.py --snapshot
```

For a core-only change, use the second command. For a change to both packages, review [the optional snapshot](hrr/Tests/interface.json) first and apply the reviewed update before computing [the core snapshot](Tests/interface.json). Check the difference by name. Preserve the internal limits and explain any changes in public findings. Rerun the complete checks for the affected libraries.

## Submit a pull request

Describe the problem, what changed and any effects on existing users. Link the issue if there is one. Report the results of `python3 -I check.py` for Lean changes and also `python3 -I hrr/check.py` for the [optional package](hrr/README.md). If resources prevent a full run, list the checks you ran and what remains unverified.

For documentation, check links and compare statements with the Lean declarations. The [Check workflow](.github/workflows/check.yml) skips changes confined to Markdown and the root `CITATION.cff`.

Original code and documentation use the [Apache License 2.0](LICENSE). Preserve third-party notices and only submit material you have the right to contribute.
