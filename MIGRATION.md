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

## Explore the library

Start with [Main theorems](MainTheorems.md) for hypotheses and direct links to proofs. The main entry point [ComplexGeometry.lean](ComplexGeometry.lean) lists all public imports.

| Topic | Source directories |
|---|---|
| Compact complex surfaces, elliptic surfaces and classification | [Surface](ComplexGeometry/Surface), [Torus](ComplexGeometry/Torus) |
| Riemann surfaces, analytic sets and divisors | [Curve](ComplexGeometry/Curve), [AnalyticSet](ComplexGeometry/AnalyticSet), [Divisor](ComplexGeometry/Divisor) |
| Holomorphic line bundles, sheaves and families over curves | [LineBundle](ComplexGeometry/LineBundle), [Sheaf](ComplexGeometry/Sheaf), [Fibration](ComplexGeometry/Fibration) |
| Complex manifolds and local analytic arguments | [Manifold](ComplexGeometry/Manifold), [Analysis](ComplexGeometry/Analysis) |
| Algebraic and topological tools | [Algebra](ComplexGeometry/Algebra), [Topology](ComplexGeometry/Topology) |
