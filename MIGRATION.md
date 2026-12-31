# Updating imports and declarations

If you use `import ComplexGeometry`, keep it. This page lists changes that affect users who import individual modules or who use declarations that were removed.

## Import local frames and duality separately

`import ComplexGeometry` still exports the declarations below. For a smaller set of dependencies, choose the module for the statement you use.

| Declaration | Module |
|---|---|
| `HolomorphicModule.HasLocalFrames` | `ComplexGeometry.Sheaf.Module.Rank.LocalFrames` |
| Local freeness and the rank of each fiber | `ComplexGeometry.Sheaf.Module.Rank.LocalFrameRank` |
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

## Replace declarations on the canonical line of the Riemann sphere

The canonical class of the Riemann sphere now follows from the isomorphism
given by the differential of the affine coordinate.
Coefficients at finite points are given by `differentialIso_coe`. At infinity the
coefficient is $-1$, by definition of `differentialValue`.

| Removed | Use instead |
|---|---|
| `RiemannSphere.coeff_differential_finite`, `coeff_differential_infinity` | [`RiemannSphere.differentialIso`](ComplexGeometry/Curve/Sphere/LineBundle/Canonical.lean) with `differentialIso_coe`, or `isTrivial_canonical_tensor_square` |

## Change the order of the forms in the pairing of Serre duality

`SerreDuality.serrePairing` now integrates $v\wedge w$, with the form $v$ of type
$(0,q)$ with values in the bundle on the left. It was $\int_X w\wedge v$. The new
pairing is $(-1)^q$ times the old one. With this order it is the
[cup product followed by evaluation and the trace](ComplexGeometry/Sheaf/Duality/Cup.lean),
without a sign. `serreDualityEquiv` and the equalities of dimensions did not change.

| Before | Now |
|---|---|
| `serrePairing E M e N hf h x y`, with the old value | `serreDualityEquiv E M e N hf h x y` |
| `serrePairing_dolbeault`, with the old value | `serreDualityEquiv_dolbeault` |
| `serrePairing_apply`, without a factor | `serrePairing_apply`, with the factor `(-1) ^ q` |
| `serrePairing_integral`, with value `(Partners.evaluation _).integrate g w.val v.val` | The same name, with value `(Partners.evaluation _).flip.integrate g v.val w.val`. For the old integral use `serreDualityEquiv_dolbeault` on the classes of `v` and `w` |
| `serrePairing_eq_trace` and `pairingDol_eq_formTrace`, with `topForm _ (contract h w.val v.val)` | The same names, with `ANNSComparison.FormSheaf.wedgeCycle (Partners.evaluation _) v w h`. In `pairingDol_eq_formTrace` the left side is now the pairing of `(Partners.evaluation _).flip` |
| `SerreDuality.contract h w v` | `ANNSComparison.FormSheaf.wedge (Partners.evaluation B.data) v w h`, equal to `(-1) ^ q` times the old form |
