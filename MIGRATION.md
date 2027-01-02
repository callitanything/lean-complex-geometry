# Updating imports and declarations

If you use `import ComplexGeometry`, keep it. This page lists changes that affect users who import individual modules or who use declarations that were removed, renamed or changed.

## Import the modules you use directly

`import ComplexGeometry` exposes the same declarations as before. `import ComplexGeometryHRR` exposes the same modules of the optional package but fewer modules of the core and of other libraries. If you also use names from the core, add `import ComplexGeometry`. Individual modules now re-export fewer of their own imports. If you import modules individually and a name or an instance is no longer found, add an import of the module that defines it. The links in [First steps](FirstSteps.md) and the [selected declarations](Tests/interface.txt) help to find that module.

## Update arguments and coefficient types

Names in this section are relative to `ComplexGeometry` unless they start with `IndexInterop`. The links go to the definitions and comparison results.

| Earlier code | What to use now |
|---|---|
| `regularFiberSectionDimension e hp L b hd` | Drop the splitting `e`. [`regularFiberSectionDimension hp L b hd`](ComplexGeometry/Fibration/DirectImage/Frame/RegularFiberDimension.lean) is the finrank of `regularFiberSections hp L b hd`. Use `regularFiberSections_eq` to compute in a chosen atlas. The empty fiber has dimension zero. |
| `ANNSComparison.existsUnique_scalarHarmonic` | For an ordinary scalar form use [`HermitianMetric.harmonicDolbeaultEquiv`](ComplexGeometry/Manifold/Hermitian/Hodge.lean). For a specified metric on the trivial line use [`HermitianMetric.scalarLineHarmonicEquiv`](ComplexGeometry/Manifold/Hermitian/ScalarHarmonic.lean). Apply the inverse to obtain a representative. |
| `ANNSComparison.existsUnique_bundleHarmonic` | [`HermitianMetric.bundleHarmonicEquiv`](ComplexGeometry/Manifold/Hermitian/BundleHarmonic.lean) sends a harmonic form to its sheaf cohomology class. Use `HermitianMetric.existsUnique_bundleHarmonicRepresentative` for the existence and uniqueness statement. |
| An integral cochain class passed to `integralDeRhamClass` or `lefschetz_one_one` | Both take [`Singular.IntegralCohomology M k`](ComplexGeometry/Topology/Cohomology/Integral/IntegralCohomology.lean), with `k = 2` for [Lefschetz](ComplexGeometry/LineBundle/Chern/OneOneClass.lean). Apply `(Singular.integralCohomologyEquiv M k).symm` to the old quotient class. The conclusion identifies `L.firstChernLift` with the given integral class, including its torsion information. |
| `deRhamIntersectionForm_mk` | [`deRhamIntersectionForm_realDeRhamClass`](ComplexGeometry/Surface/Orientation/ProductPeriod.lean) uses the [real class map](ComplexGeometry/Manifold/OneForm/Cohomology/RealDeRhamClass.lean) on closed real forms. |
| `IndexInterop.ChernWeil.period_weight_form` with `TauCeti.deRhamCohomology.mk 𝓘(ℝ, E) 2 ⟨a.form, a.closed⟩` | [The statement](hrr/ComplexGeometryHRR/ChernWeil/LineClass.lean) now uses [`realDeRhamClass E M 2 ⟨a.form, a.closed⟩`](ComplexGeometry/Manifold/OneForm/Cohomology/RealDeRhamClass.lean). The two classes are equal by definition, so the theorem still proves a goal written in the old form. To rewrite with it, state the goal with `realDeRhamClass`. |
| `Singular.deRhamHom_wedge` and `Singular.exists_local_data` with `TauCeti.deRhamCohomology.mk I k` | [`realDeRhamClassOfModel I M k`](ComplexGeometry/Manifold/OneForm/Cohomology/RealDeRhamClass.lean) is the same map on a real manifold with any model. On a complex manifold `realDeRhamClass E M k` is its case `I = 𝓘(ℝ, E)`. All three agree by definition, so the theorems still prove goals written in the old form. To rewrite with them, state the goal with `realDeRhamClassOfModel`. |
| `HolBundle.Presentation.Dolbeault.Dol P p q` in the types of the selected comparisons of Dolbeault cohomology with sheaf cohomology and of the traces | [`presentationDolbeaultCohomology P p q`](ComplexGeometry/Sheaf/Dolbeault/Presentation.lean) is an abbreviation for the same type. Existing code needs no change. |
| Coordinate arguments to `IndexInterop.evenIntegral`, `IndexInterop.tangentChern` and `IndexInterop.sheafChern` | With `import ComplexGeometryHRR`, omit the coordinates. To compare with an explicit choice, use [`evenIntegral_eq_inCoordinates`](hrr/ComplexGeometryHRR/IntegralComparison.lean), [`tangentChern_eq_inCoordinates`](hrr/ComplexGeometryHRR/TopChernNumber.lean) or [`sheafChern_eq_inCoordinates`](hrr/ComplexGeometryHRR/SheafChernCoordinates.lean) in `IndexInterop`. |

To compare harmonic representatives with a different choice of coordinates or metrics, use
[`HermitianMetric.scalarHarmonicCoordinatesEquiv`](ComplexGeometry/Manifold/Hermitian/ScalarHarmonicCoordinates.lean)
or [`HermitianMetric.bundleHarmonicCoordinatesEquiv`](ComplexGeometry/Manifold/Hermitian/BundleHarmonicCoordinates.lean).
Their `_apply` theorems identify the cohomology classes. Changing the metric can change the representative.

The dimension proofs in [Noether's identity on a minimal model](ComplexGeometry/Surface/MinimalModel/NoetherTransfer.lean)
now come from `M.minimal.dimension`. Existing uses of `M.finrank` still work.
The [Lefschetz operator](ComplexGeometry/Manifold/Hermitian/HardLefschetz.lean)
now accepts a σ-compact Hausdorff manifold with a finite-dimensional model.
The hard Lefschetz theorem still assumes a compact Kähler manifold.

## Replace intermediate proof steps

Four lemmas are now private. These are the related public statements.

| Private lemma in `ComplexGeometry` | Public statement |
|---|---|
| `FrechetOperator.rest_le_range` | Use `(FrechetOperator.range_eq_rest C h hf).ge` under the same regularity and finiteness assumptions. [`range_le_rest`](ComplexGeometry/Analysis/FrechetHodge/EvenOdd.lean) gives the other inclusion without those assumptions. |
| `DolIndex.index_paired` and `DolIndex.paired_sum` | [`DolIndex.index_eq_sum`](ComplexGeometry/Analysis/FrechetHodge/Dolbeault.lean) gives the alternating sum directly. The intermediate grouping by pairs has no public replacement. |
| `SerreDuality.dualDolbeaultEquiv_eq` | Use [`SerreDuality.dualDolbeaultEquiv` and `SerreDuality.serreDualityEquiv_dolbeault`](ComplexGeometry/Sheaf/Duality/Pairing.lean) for the comparison map and the value of duality. The factorization through the vendored comparison has no public replacement. |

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

## Use the named fundamental class of a curve

`curveFundamentalClass B` is a new name for `-complexFundamentalClass B`. No existing declaration changed its value, and statements that use `curveClass` need no edit. A proof that unfolds `curveClass` now meets `curveFundamentalClass B`. Rewrite with `curveFundamentalClass_eq_neg` to recover the negation. The theorem `chernPeriods_curveFundamentalClass` states the degree formula for it. The [conventions](Conventions.md#chern-classes-and-fundamental-classes) say which classes have the opposite sign.

## Use American spelling in names

The names of declarations, namespaces, modules and files now use `Fiber`, `Center` and `Neighborhood`. They used `Fibre`, `Centre` and `Neighbourhood` before. Lowercase forms and derived forms such as `centred` change in the same way. For example, `kodaira_fibre_classification` is now `kodaira_fiber_classification`, and the module `ComplexGeometry.Curve.Point.Fibre` is now `ComplexGeometry.Curve.Point.Fiber`. The statements did not change, and the old names were not kept.

To update your files, commit them and run this command in the directory that contains them. It also changes your own names and comments that use the old spelling.

```sh
find . -name .lake -prune -o -name '*.lean' -type f -exec perl -pi -e \
  'BEGIN { %n = (ibre => "iber", ibred => "ibered", entre => "enter", entred => "entered", eighbour => "eighbor") } s/\b(?:ANNS|Oka)\.[\w.]+(*SKIP)(*FAIL)|(?<=[Ff])ibred?|(?<=[Cc])entred?|(?<=[Nn])eighbour/$n{$&}/g' {} +
```

The bundled libraries keep their spelling, and the command skips names that start with `ANNS.` or `Oka.`. Restore the old spelling by hand in the first three cases below, and use the full name in the last one:

- short names from these two libraries after `open`, such as `atFibre` after `open ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge`, or `FibrePairs.trace` after `open Oka.Grauert`;
- fields and lemmas of these two libraries in dot notation, such as `C.centre` for `C : Oka.Grauert.Montel.Coordinates A U`;
- the few Mathlib names with the old spelling, such as `FibreFunctor.end_isUnit`;
- a short name that is now ambiguous. For example, after `open Set ComplexGeometry.ShearLattice`, write `ShearLattice.center`, because `center` can also mean `Set.center`.

## Use the Chern character for every rank

The modules `ComplexGeometryHRR.NewtonTwo` and `ComplexGeometryHRR.NewtonTwoCohomology` of the optional package were removed, with `IndexInterop.newton_polynomial_two` and `IndexInterop.newton_two_cohomology`. For the Chern character of weight two use `IndexInterop.two_mul_evenCharacter_two` in `ComplexGeometryHRR.CharacterLow`, which holds for every rank. `IndexInterop.global_character_two` keeps its statement.
