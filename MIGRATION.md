# Updating imports

If you use `import ComplexGeometry`, keep it. The library still exports the same Lean namespaces. The reorganization changes the names of individual modules. For example, the Riemann–Roch theorem for line bundles on a compact Riemann surface now lives under `Curve`.

```lean
import ComplexGeometry.Curve.RiemannRoch.Basic
```

## Find a module

[ModuleRenames.tsv](ModuleRenames.tsv) lists every project module at the time of the reorganization. Each row has the old name and the new name separated by one tab, with no header. For an exact lookup from the package root, run

```sh
awk -F '\t' '$1 == "ComplexGeometry.LineBundle.RiemannRoch" {print $2}' ModuleRenames.tsv
```

The following paths all start with `ComplexGeometry.`.

| Previous import | Current import |
|---|---|
| `LineBundle.RiemannRoch` | [`Curve.RiemannRoch.Basic`](ComplexGeometry/Curve/RiemannRoch/Basic.lean) |
| `LineBundle.CurveSerreDuality` | [`Curve.SerreDuality.Basic`](ComplexGeometry/Curve/SerreDuality/Basic.lean) |
| `Sheaf.Grauert` | [`Sheaf.Coherent.Grauert`](ComplexGeometry/Sheaf/Coherent/Grauert.lean) |
| `Surfaces.PointBlowup` | [`Surface.Blowup.Basic`](ComplexGeometry/Surface/Blowup/Basic.lean) |
| `Surfaces.MinimalExistence` | [`Surface.MinimalModel.Existence`](ComplexGeometry/Surface/MinimalModel/Existence.lean) |
| `Surfaces.EllipticDualFormula` | [`Surface.Elliptic.Canonical.BundleFormula`](ComplexGeometry/Surface/Elliptic/Canonical/BundleFormula.lean) |

Replace the module name in each affected import. Preserve modifiers such as `public` and `all`. A directory name alone need not be an importable module. Check a specific import with `lake build +ComplexGeometry.Curve.RiemannRoch.Basic` and rebuild the packages that depend on it. Scripts that name source files or generated files also need the corresponding paths.

## Import local frames and duality separately

`import ComplexGeometry` still exports the declarations below. For a smaller set of dependencies, choose the module for the statement you use.

| Declaration | Module |
|---|---|
| `HolomorphicModule.HasLocalFrames` | `ComplexGeometry.Sheaf.Module.Rank.LocalFrames` |
| Local freeness and the rank of each fibre | `ComplexGeometry.Sheaf.Module.Rank.LocalFrameRank` |
| `ANNSComparison.framedBundleIso` | `ComplexGeometry.Sheaf.Comparison.ANNS.Bundle.Presentation` |
| `SerreDuality.groupComparison` | `ComplexGeometry.Sheaf.Duality.Groups.Basic` |
| `SerreDuality.groupEquiv` and `comparison_abstract` | `ComplexGeometry.Sheaf.Duality.Groups.Equivalence` |
| `SerreDuality.exceeds_abstract` | `ComplexGeometry.Sheaf.Duality.Groups.Excess` |

`ANNSComparison.HasFrames` remains an abbreviation for the local frame condition.
If your file obtained line bundle or duality lemmas through `Bundle.Columns` or `Bundle.Presentation`, import their defining modules explicitly. For example, `ANNSComparison.bundleIso` and `ANNSComparison.finrank_dual_bound` use the following imports, respectively.

```lean
import ComplexGeometry.Sheaf.Comparison.ANNS.LineBundles
import ComplexGeometry.Sheaf.Comparison.ANNS.Bundle.DualBound
```

## Import the plurigenus period alongside the numerical table

`ComplexGeometry.Surface.Classification.Table.Numbers` and
`ComplexGeometry.Surface.Classification.Table.Columns` describe the
numerical conditions in Table 10. They no longer import the geometry
of pluricanonical forms. If you used either module to access
[`firstPluricanonicalDegree`](ComplexGeometry/Manifold/Canonical/Ring/PlurigenusPeriod.lean)
or its lemmas, add the following import.

```lean
import ComplexGeometry.Manifold.Canonical.Ring.PlurigenusPeriod
```

The umbrella import `ComplexGeometry` still includes all three modules.

## Explore the library

Start with [Main theorems](MainTheorems.md) for hypotheses and direct links to proofs. The main entry point [ComplexGeometry.lean](ComplexGeometry.lean) lists all public imports.

| Topic | Source directories |
|---|---|
| Compact complex surfaces, elliptic surfaces and classification | [Surface](ComplexGeometry/Surface), [Torus](ComplexGeometry/Torus) |
| Riemann surfaces, analytic sets and divisors | [Curve](ComplexGeometry/Curve), [AnalyticSet](ComplexGeometry/AnalyticSet), [Divisor](ComplexGeometry/Divisor) |
| Holomorphic line bundles, sheaves and families over curves | [LineBundle](ComplexGeometry/LineBundle), [Sheaf](ComplexGeometry/Sheaf), [Fibration](ComplexGeometry/Fibration) |
| Complex manifolds and local analytic arguments | [Manifold](ComplexGeometry/Manifold), [Analysis](ComplexGeometry/Analysis) |
| Algebraic and topological tools | [Algebra](ComplexGeometry/Algebra), [Topology](ComplexGeometry/Topology) |

## Replace declarations removed with the comparison of holomorphic forms

The following declarations were removed when the comparison of holomorphic
forms and the de Rham comparison in every degree made them redundant.

| Removed | Use instead |
|---|---|
| `HolomorphicForm.representative`, `representative_apply`, `representative_eventuallyEq` | The declarations of the same names in `HolomorphicDeRham`, from [`Sheaf.HolomorphicDeRham.Representative`](ComplexGeometry/Sheaf/HolomorphicDeRham/Representative.lean) |
| `SurfaceAnalysis.Betti.realHomologyEquiv` | [`finrank_deRhamCohomology`](ComplexGeometry/Manifold/OneForm/Cohomology/DeRhamPeriods.lean) for the comparison of ranks |
| `IndexInterop.LineFrame.frame_singleton` | `HolomorphicModule.IsFrame.isFreeTuple` |
| `IndexInterop.LineFrame.line_frames` | `LineCocycle.hasLocalFrames` |
| `IndexInterop.transferred_velocity` | `ANNSComparison.velocity_eq` |
| `IndexInterop.preferred_tangent_read` | `ANNSComparison.tangent_read_self` |
| `IndexInterop.preferred_tangent_write` | `ANNSComparison.tangent_write` |

`IndexInterop.cotangentSheafIso` keeps its name and type. Import
`ComplexGeometryHRR.CotangentHRR` for it. The module
`ComplexGeometryHRR.CotangentSheafIso` no longer exists.

These helpers of the optional package have no replacement:
`IndexInterop.good_iff_banach`, `covectorModelEquiv`,
`covector_express_chart`, `covector_good_iff_regular`,
`cotangent_section_iff`, `cotangentSectionToCore` and
`cotangentSectionToCore_bijective`. The comparison they supported is
[`ANNSComparison.omegaIso`](ComplexGeometry/Sheaf/Comparison/ANNS/Form/SheafIso.lean)
in degree one.

The implicit arguments of `HolomorphicDeRham.representative`,
`representative_apply` and `representative_restrict` changed order when
their universes were generalized. Calls with explicit arguments are
unaffected.
